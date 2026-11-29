"""Verify the Lean declarations and their Omega ports against the pinned compilers and upstream libraries."""
import argparse
from concurrent.futures import ThreadPoolExecutor
from contextlib import nullcontext
import hashlib
import json
import os
from functools import lru_cache
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from threading import Lock
from dataclasses import dataclass, replace


ROOT = Path(__file__).resolve().parent
COMPILER = ROOT / ".omega"
PROGRESS_LOCK = Lock()
LEAN_COMMIT = "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9"


@dataclass(frozen=True)
class NegativeControl:
    original: str
    replacement: str
    refusal: tuple[str, ...]


@dataclass(frozen=True)
class Port:
    name: str
    lean_file: str
    lean_theorem: str
    controls: list[NegativeControl]
    source_name: str = "law.omg"
    axiom_dependencies: tuple[str, ...] = ()
    replay: bool = True
    source_directory: str = ""
    mathlib_module: str = ""
    compiled_boolean_form: str = ""
    source_dependencies: tuple[str, ...] = ()
    lean_type: str = ""
    run_source: bool = False
    inventory_module: str = ""
    compiled_integer_form: str = ""
    saved_caller: str = "main.omg"


def product_function_equalities():
    for theorem, machine, right_machine, types, args, curried in (
        ("map_id", "map_identity", "pair_coordinates", "A, B", "", "A -> B -> |prod|::Pair<A, B>"),
        ("map_id'", "map_identity", "pair_coordinates", "A, B", "", "A -> B -> |prod|::Pair<A, B>"),
        ("swap_swap_eq", "swap_twice", "pair_coordinates", "A, B", "", "A -> B -> |prod|::Pair<A, B>"),
        ("map_comp_swap", "map_swap", "map_swap_right", "A, B, C, D", "f, g", "B -> A -> |prod|::Pair<C, D>"),
        ("map_comp_map", "compose_maps", "compose_maps_right", "A, B, C, D, E, F", "f, g, h, i", "A -> B -> |prod|::Pair<E, F>"),
    ):
        left = f"{machine}_left::<{types}>({args})"
        right = f"{right_machine}::<{types}>({args})"
        begin = f"refl: (f: {curried}) -> eq(f, f)"
        original = begin + f"\n): eq({left}, {right})"
        wrong = begin + f", unrelated: {curried}\n): eq({left}, unrelated)"
        yield Port(f"Prod.{theorem}", "ProductFunctionEqualities", f"ProductFunctions.{theorem}",
                   [NegativeControl(original, wrong, (f"the mathematical declaration `{machine}` is not well formed", "TypeMismatch"))],
                   axiom_dependencies=("Quot.sound",) if theorem == "swap_swap_eq" else (),
                   source_directory="Prod", source_name="function_maps.omg", source_dependencies=("operations.omg",),
                   replay=False)


def product_ports():
    first = "|prod|::first::<A, B>(p)"
    second = "|prod|::second::<A, B>(p)"
    make = "|prod|::make::<A, B>"
    pair = "|prod|::Pair<A, B>"

    def port(name, changes):
        if name in ("eta", "swap_swap", "map_map"):
            changes.append(("    transition p { |prod|::Pair::Mk { first, second } -> {} }", ""))
        controls = [NegativeControl(before, after, (f"cannot prove ensures contract for `{name}`",
                                                     "no available equality proves the stated Identity"))
                    for before, after in changes]
        return Port(f"Prod.{name}", "ProdLaws", f"Products.{name}", controls, source_directory="Prod",
                    source_name=f"{name}.omg", source_dependencies=("operations.omg",), replay=False)

    # An arbitrary endomorphism can alter a component even when its type stays the same.
    for name, result_type, left, right, wrong in [
        ("eta", pair, f"{make}({first}, {second})", "p", f"{make}(other({first}), {second})"),
        ("swap_swap", pair, "|prod|::swap::<B, A>(|prod|::swap::<A, B>(p))", "p",
         f"{make}(other({first}), {second})"),
        ("swap_prod_mk", "|prod|::Pair<B, A>", f"|prod|::swap::<A, B>({make}(a, b))",
         "|prod|::make::<B, A>(b, a)", "|prod|::make::<B, A>(b, other(a))"),
    ]:
        equality = f"|proof|::Identity::<{result_type}>({left}, "
        yield port(name, [(equality + right + ");", "(other: A -> A) -> " + equality + wrong + ");")])

    def changed_maps(name, arguments, pair, left, right, changes):
        equality = arguments + f"|proof|::Identity::<{pair}>(\n        {left},\n        "
        statement = equality + right + ");"
        return port(name, [(statement, f"(other: {domain}) -> " + equality + right.replace(original, replacement) + ");")
                           for domain, original, replacement in changes])

    maps = "(f: A -> C) -> (g: B -> D) -> "
    yield changed_maps("map_apply", maps, "|prod|::Pair<C, D>",
                       f"|prod|::map::<A, B, C, D>(f, g, {make}(a, b))",
                       "|prod|::make::<C, D>(f(a), g(b))", [("A -> C", "f(a)", "other(a)"), ("B -> D", "g(b)", "other(b)")])
    yield changed_maps("map_map", maps + "(h: C -> E) -> (i: D -> F) -> ", "|prod|::Pair<E, F>",
                       "|prod|::map::<C, D, E, F>(h, i, |prod|::map::<A, B, C, D>(f, g, p))",
                       "|prod|::map::<A, B, E, F>(|prod|::compose::<A, C, E>(h, f), |prod|::compose::<B, D, F>(i, g), p)",
                       [("C -> E", "(h, f)", "(other, f)"), ("D -> F", "(i, g)", "(other, g)")])


def product_projection_ports():
    maps = "(f: A -> C) -> (g: B -> D) -> "
    source_pair = "|prod|::swap::<A, B>(p)"
    mapped_pair = "|prod|::map::<A, B, C, D>(f, g, p)"
    for name, wrapper, parameters, output, left, right in [
        ("fst_swap", "fstSwap", "A, B", "B", f"|prod|::first::<B, A>({source_pair})", "|prod|::second::<A, B>(p)"),
        ("snd_swap", "sndSwap", "A, B", "A", f"|prod|::second::<B, A>({source_pair})", "|prod|::first::<A, B>(p)"),
        ("map_fst", "mapFst", "A, B, C, D", "C", f"|prod|::first::<C, D>({mapped_pair})", "f(|prod|::first::<A, B>(p))"),
        ("map_snd", "mapSnd", "A, B, C, D", "D", f"|prod|::second::<C, D>({mapped_pair})", "g(|prod|::second::<A, B>(p))"),
    ]:
        equality = f"|proof|::Identity::<{output}>("
        if name.startswith("map_"):
            equality = maps + equality + f"\n        {left},\n        "
        else:
            equality += left + ", "
        original = equality + right + ");"
        wrong = f"(change: {output} -> {output}) -> " + equality + f"change({right}));"
        case = f"ensures {name}_statement::<{parameters}>(p)\n{{\n"
        split = "    transition p { |prod|::Pair::Mk { first, second } -> {} }"
        failure = f"cannot prove ensures contract for `{name}`"
        reason = "no available equality proves the stated Identity"
        yield Port(f"Prod.{name}", "ProdProjections", f"ProductProjections.{wrapper}", [
            NegativeControl(original, wrong, (failure + " in the case `Mk`", reason)),
            NegativeControl(case + split, case, (failure + ":", reason)),
        ], source_directory="Prod", source_name="projections.omg", source_dependencies=("operations.omg",), replay=False)


def mathlib_option_eliminator_ports():
    def port(name, wrapper, machine, changes, axioms=()):
        reason = "no available equality proves the stated Identity"
        return Port(f"Option.elim'_{name}", "MathlibOptionEliminators", f"OptionEliminators.{wrapper}",
                    [NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
                     for old, new in changes], source_name="eliminators.omg", source_directory="Option.map_equations",
                    source_dependencies=("definitions.omg",), mathlib_module="Mathlib.Data.Option.Defs",
                    axiom_dependencies=axioms, replay=False)

    bind = "(fallback: B) -> (f: A -> B) -> |proof|::Identity::<B>(\n        "
    none = "elim_prime::<A, B>(fallback, f, |opt|::none::<A>()), fallback)"
    yield port("none", "atNone", "elim_none", [
        (bind + none, "(other: B) -> " + bind + none.replace(", fallback)", ", other)")),
    ])
    some = "elim_prime::<A, B>(fallback, f, |opt|::some::<A>(a)), f(a))"
    yield port("some", "atSome", "elim_some", [
        (some, some.replace(", f(a))", ", fallback)")),
        (bind + some, "(other: A -> B) -> " + bind + some.replace(", f(a))", ", other(a))")),
    ])
    fbind = "(f: |opt|::Option<A> -> B) -> |proof|::Identity::<B>(\n        "
    rebuilt = "elim_prime::<A, B>(f(|opt|::none::<A>()), apply_some::<A, B>(f), x), f(x))"
    yield port("none_some", "noneSome", "elim_none_some", [
        (rebuilt, rebuilt.replace(", f(x))", ", f(|opt|::none::<A>()))")),
        (fbind + rebuilt, "(other: B) -> " + fbind + rebuilt.replace("f(|opt|::none::<A>())", "other")),
    ], ("Quot.sound",))
    same = "elim_prime::<A, B>(fallback, f, x), elim::<A, B>(x, fallback, f))"
    yield port("eq_elim", "eqElim", "elim_eq_elim", [
        (same, same.replace(", elim::<A, B>(x, fallback, f))", ", fallback)")),
        (bind + same, "(other: B) -> " + bind + same.replace("x, fallback, f)", "x, other, f)")),
    ])


def option_fallback_ports():
    none = "|opt|::none::<A>()"
    some = "|opt|::some::<A>(a)"

    def port(name, right, alternatives, *, observe=False, axioms=()):
        def end_of_law(result):
            value = f"observe({result})" if observe else result
            return f"\n        {value});\n\npublic machine {name}<"

        controls = []
        for wrong, case in alternatives:
            refusal = f"cannot prove ensures contract for `{name}`"
            if case:
                refusal += f" in the case `{case}`"
            controls.append(NegativeControl(end_of_law(right), end_of_law(wrong),
                                            (refusal, "no available equality proves the stated Identity")))
        return Port(f"Option.{name}", "OptionFallback", f"OptionFallback.{name}", controls,
                    source_directory="Option.map_equations", source_name="fallback.omg",
                    source_dependencies=("definitions.omg", "bind_operations.omg"),
                    axiom_dependencies=axioms, replay=False)

    yield port("some_or", some, [("y", None)])
    yield port("none_or", "y", [(none, None)])
    yield port("or_some", "|opt|::some::<A>(get_default::<A>(x, a))",
               [(some, "Some"), ("x", "None")], observe=True)
    yield port("or_none", "x", [(none, "Some")])
    yield port("or_self", "x", [(none, "Some")])
    yield port("or_assoc", "fallback::<A>(x, fallback::<A>(y, z))",
               [("fallback::<A>(x, fallback::<A>(z, y))", "None"),
                ("fallback::<A>(y, z)", "Some")], observe=True)
    mapped_x = "|opt|::map::<A, B>(f, x)"
    mapped_y = "|opt|::map::<A, B>(f, y)"
    yield port("map_or", f"fallback::<B>({mapped_x}, {mapped_y})", [(mapped_x, "None"), (mapped_y, "Some")])

    # The equation for None has only one payload, so quantify over a function
    # that can change it to obtain a well-typed false conclusion.
    equation = f"|proof|::Identity::<A>(\n        get_default::<A>({none}, a),\n        a);"
    yield replace(port("getD_none", "a", []), controls=[NegativeControl(
        equation, "(change: A -> A) -> " + equation.replace("\n        a);", "\n        change(a));"),
        ("cannot prove ensures contract for `getD_none`", "no available equality proves the stated Identity"))])
    yield port("getD_some", "a", [("b", None)])
    yield port("getD_or", "get_default::<A>(x, get_default::<A>(y, a))",
               [("get_default::<A>(y, a)", "Some"), ("get_default::<A>(x, a)", "None")],
               observe=True, axioms=("propext",))
    yield port("getD_map", "f(get_default::<A>(x, a))", [("f(a)", "Some")])
    yield port("getD_join", f"get_default::<A>(get_default::<|opt|::Option<A>>(x, {some}), a)",
               [("a", "Some")], observe=True, axioms=("propext",))


def option_consumer_ports():
    def equation(name, group, original, replacement, *, case=None, axioms=()):
        diagnostic = f"cannot prove ensures contract for `{name}`"
        if case:
            diagnostic += f" in the case `{case}`"
        controls = [NegativeControl(original, replacement, (diagnostic, "no available equality proves the stated Identity"))]
        if name in ("bind_assoc", "bind_join"):
            for label, arm in (("None", "None -> {},\n"), ("Some", "Some { value } -> {}\n")):
                controls.append(NegativeControl(
                    "        |opt|::Option::" + arm, "",
                    (f"match over `Option` does not cover `Option::{label}`",),
                ))
        return Port(
            f"Option.{name}", "OptionConsumers", f"OptionConsumers.{name}", controls,
            source_directory="Option.map_equations", source_name=f"{group}.omg",
            source_dependencies=("definitions.omg", "bind_operations.omg"),
            axiom_dependencies=axioms, replay=False,
        )

    yield equation(
        "bind_none", "bind_constructors",
        "(f: A -> |opt|::Option<B>) -> |proof|::Identity::<|opt|::Option<B>>(\n"
        "        |ops|::bind::<A, B>(f, |opt|::none::<A>()),\n"
        "        |opt|::none::<B>())",
        "(x: |opt|::Option<A>) -> (f: A -> |opt|::Option<B>) -> |proof|::Identity::<|opt|::Option<B>>(\n"
        "        |ops|::bind::<A, B>(f, x),\n"
        "        |opt|::none::<B>())",
    )
    yield equation(
        "bind_some", "bind_constructors",
        "        f(a));",
        "        |opt|::none::<B>());",
    )
    yield equation(
        "bind_fun_some", "bind_identity",
        "        x);",
        "        |opt|::none::<A>());",
        case="Some",
    )
    yield equation(
        "bind_fun_none", "bind_identity",
        "|proof|::Type<v> =\n    |proof|::Identity::<|opt|::Option<B>>(\n"
        "        |ops|::bind::<A, B>(|ops|::ignore_and_return_none::<A, B>(), x),",
        "|proof|::Type<max(u, v)> =\n"
        "    (f: A -> |opt|::Option<B>) -> |proof|::Identity::<|opt|::Option<B>>(\n"
        "        |ops|::bind::<A, B>(f, x),",
        case="Some",
    )
    yield equation(
        "bind_assoc", "bind_assoc",
        "        |ops|::bind::<A, C>(|ops|::compose::<A, |opt|::Option<B>, |opt|::Option<C>>(|ops|::bind::<B, C>(g), f), x));",
        "        |opt|::none::<C>());",
        case="Some",
    )
    yield equation(
        "join_none", "join_constructors",
        "|proof|::Identity::<|opt|::Option<A>>(\n"
        "        |ops|::join::<A>(|opt|::none::<|opt|::Option<A>>()),\n"
        "        |opt|::none::<A>())",
        "|proof|::Identity::<|opt|::Option<|opt|::Option<A>>>(\n"
        "        |ops|::join::<|opt|::Option<A>>(|opt|::none::<|opt|::Option<|opt|::Option<A>>>()),\n"
        "        |opt|::some::<|opt|::Option<A>>(|opt|::none::<A>()))",
    )
    yield equation(
        "join_some", "join_constructors",
        "        x);",
        "        |opt|::none::<A>());",
    )
    yield equation(
        "map_eq_bind", "bind_map",
        "        |ops|::bind::<A, B>(|ops|::compose::<A, B, |opt|::Option<B>>(|opt|::some::<B>(), f), x));",
        "        |opt|::none::<B>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "bind_map", "bind_map",
        "        |ops|::bind::<A, C>(|ops|::compose::<A, B, |opt|::Option<C>>(g, f), x));",
        "        |opt|::none::<C>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "map_bind", "bind_map",
        "        |ops|::bind::<A, C>(|ops|::compose::<A, |opt|::Option<B>, |opt|::Option<C>>(|opt|::map::<B, C>(g), f), x));",
        "        |opt|::none::<C>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "bind_join", "join_bind",
        "        |ops|::bind::<|opt|::Option<A>, B>(|ops|::bind::<A, B>(f), x));",
        "        |opt|::none::<B>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "join_map_eq_map_join", "join_map",
        "        |opt|::map::<A, B>(f, |ops|::join::<A>(x)));",
        "        |opt|::none::<B>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "join_join", "join_map",
        "        |ops|::join::<A>(|opt|::map::<|opt|::Option<|opt|::Option<A>>, |opt|::Option<A>>(|ops|::join::<A>(), x)));",
        "        |opt|::none::<A>());",
        case="Some", axioms=("propext",),
    )
    yield equation(
        "bind_map_comm", "join_map",
        "        |ops|::bind::<|opt|::Option<B>, B>(identity::<|opt|::Option<B>>(), |opt|::map::<|opt|::Option<A>, |opt|::Option<B>>(|opt|::map::<A, B>(f), x)));",
        "        |opt|::none::<B>());",
        case="Some", axioms=("propext",),
    )


def missing_sum_cases(name, parameters):
    prefix = f"ensures {name}_statement::<{parameters}>(s)\n{{\n    transition s {{\n"
    left = "        |sum|::Sum::Inl { value } -> {},\n"
    right = "        |sum|::Sum::Inr { value } -> {}\n"
    for missing, remaining in (("Inl", right), ("Inr", left)):
        yield NegativeControl(prefix + left + right, prefix + remaining,
                              (f"match over `Sum` does not cover `Sum::{missing}`",))


def sum_ports():
    maps = "(f: A -> C) -> (g: B -> D) -> "
    more_maps = "(h: C -> E) -> (i: D -> F) -> "

    def law(name, wrapper, binders, result_type, lhs, rhs, mutations, case_parameters=None):
        equality = f"{binders}|proof|::Identity::<|sum|::Sum<{result_type}>>(\n        {lhs},\n        "
        statement = equality + rhs + ");"
        refusal = (f"cannot prove ensures contract for `{name}`", "no available equality proves the stated Identity")
        controls = [NegativeControl(statement, f"(other: {other_type}) -> " + equality + replacement + ");", refusal)
                    for other_type, replacement in mutations]
        if case_parameters:
            controls.extend(missing_sum_cases(name, case_parameters))
        return Port(f"Sum.{name}", "SumLaws", f"SumLaws.{wrapper}", controls, source_directory="Sum",
                    source_name="laws.omg", source_dependencies=("operations.omg",), replay=False)

    for ctor, opposite, var, payload, level, map_type, func in [
        ("inl", "inr", "a", "A", "u", "D", "f"), ("inr", "inl", "b", "B", "v", "C", "g"),
    ]:
        value = f"|sum|::{ctor}::<A, B>({var})"
        swap = f"swap_{ctor}"
        swapped = f"|sum|::swap::<A, B>({value})"
        expected = f"|sum|::{opposite}::<B, A>({var})"
        # With equal payload types either tag type-checks, so the refusal tests which tag swap returns.
        original = (f": |proof|::Type<max(u, v)> =\n    |proof|::Identity::<|sum|::Sum<B, A>>(\n"
                    f"        {swapped},\n        {expected});")
        common = f"{payload}, {payload}"
        same_tag = (f": |proof|::Type<{level}> =\n    |proof|::Identity::<|sum|::Sum<{common}>>(\n"
                    f"        {swapped.replace('A, B', common)},\n        |sum|::{ctor}::<{common}>({var}));")
        yield Port(f"Sum.{swap}", "SumLaws", "SumLaws.swap" + ctor.title(),
                   [NegativeControl(original, same_tag, (f"cannot prove ensures contract for `{swap}`",
                                                         "no available equality proves the stated Identity"))],
                   source_directory="Sum", source_name="laws.omg", source_dependencies=("operations.omg",),
                   replay=False)
        yield law(f"map_{ctor}", "map" + ctor.title(), maps, "C, D", f"|sum|::map::<A, B, C, D>(f, g, {value})",
                  f"|sum|::{ctor}::<C, D>({func}({var}))", [(map_type, f"|sum|::{opposite}::<C, D>(other)")])

    yield law("swap_swap", "swapSwap", "", "A, B", "|sum|::swap::<B, A>(|sum|::swap::<A, B>(s))", "s",
              [("|sum|::Sum<A, B> -> |sum|::Sum<A, B>", "other(s)")], case_parameters="A, B")
    left_comp = "|sum|::compose::<A, C, E>(h, f)"
    right_comp = "|sum|::compose::<B, D, F>(i, g)"
    rhs = f"|sum|::map::<A, B, E, F>({left_comp}, {right_comp}, s)"
    yield law("map_map", "mapMap", maps + more_maps, "E, F",
              "|sum|::map::<C, D, E, F>(h, i, |sum|::map::<A, B, C, D>(f, g, s))", rhs,
              [("A -> E", rhs.replace(left_comp, "other")), ("B -> F", rhs.replace(right_comp, "other"))],
              case_parameters="A, B, C, D, E, F")


def sum_observer_ports():
    for side, other in (("left", "right"), ("right", "left")):
        for case, var in (("inl", "a"), ("inr", "b"), ("swap", "s")):
            name = f"is_{side}_{case}"
            if case == "swap":
                observed = f"|obs|::is_{side}::<B, A>(|sum|::swap::<A, B>(s))"
                expected = f"|obs|::is_{other}::<A, B>(s)"
                wrong = f"|obs|::is_{side}::<A, B>(s)"
            else:
                observed = f"|obs|::is_{side}::<A, B>(|sum|::{case}::<A, B>({var}))"
                expected, wrong = (("true", "false") if (side == "left") == (case == "inl")
                                   else ("false", "true"))
            controls = [NegativeControl(f"{observed}, {expected}", f"{observed}, {wrong}",
                                        (f"cannot prove ensures contract for `{name}`",
                                         "no available equality proves the stated Identity"))]
            if case == "swap":
                controls.extend(missing_sum_cases(name, "A, B"))
            yield Port(f"Sum.is{side.title()}_{case}", "SumObservers", f"SumObservers.{side}{case.title()}",
                       controls, source_directory="Sum", source_name="is_laws.omg",
                       source_dependencies=("observations.omg", "operations.omg"), replay=False)


def sum_eliminator_ports():
    def control(machine, carrier, left, right, binder, wrong, case=None):
        goal = f"|proof|::Identity::<{carrier}>(\n        {left},\n        {right});"
        changed = f"(other: {binder}) -> |proof|::Identity::<{carrier}>(\n        {left},\n        {wrong});"
        failure = f"cannot prove ensures contract for `{machine}`"
        if case:
            failure += f" in the case `{case}`"
        return NegativeControl(goal, changed, (failure, "no available equality proves the stated Identity"))

    def observed(machine, left, right):
        return control(machine + "_proof", "Y", f"observe({left})", f"observe({right})", "R -> Y", f"other({right})")

    def port(name, wrapper, controls):
        return Port(f"Sum.{name}", "SumEliminators", f"SumEliminators.{wrapper}", controls,
                    source_directory="Sum", source_name="eliminators.omg", source_dependencies=("operations.omg",),
                    replay=False)

    for ctor, wrapper, argument, domain, function in [
        ("inl", "atLeft", "a", "A", "f"), ("inr", "atRight", "b", "B", "g"),
    ]:
        name = f"elim_{ctor}"
        arguments = f"::<A, B, R>(f, g, |sum|::{ctor}::<A, B>({argument}))"
        right = f"{function}({argument})"
        yield port(name, wrapper, [
            control(name, "R", "elim" + arguments, right, domain + " -> R", f"other({argument})"),
            observed(name, "elim_proof" + arguments, right),
        ])

    mapped = "::<C, D, R>(h, i, |sum|::map::<A, B, C, D>(f, g, s))"
    compositions = "::<A, B, R>({fn}::<A, C, R>(h, f), {fn}::<B, D, R>(i, g), s)"
    right = "elim" + compositions.format(fn="|sum|::compose")
    yield port("elim_map", "afterMap", [
        control("elim_map", "R", "elim" + mapped, right, "C -> R", right.replace("(h, f)", "(other, f)"), "Inl"),
        control("elim_map", "R", "elim" + mapped, right, "D -> R", right.replace("(i, g)", "(other, g)"), "Inr"),
        observed("elim_map", "elim_proof" + mapped, "elim_proof" + compositions.format(fn="compose_proof")),
    ])


def sum_map_observation_ports():
    for side, other, parameter, result, function, present, wrapper in [
        ("left", "right", "A", "C", "f", "Inl", "Left"),
        ("right", "left", "B", "D", "g", "Inr", "Right"),
    ]:
        for kind in ("is", "get"):
            name = f"{kind}_{side}_map"
            observation = f"|obs|::{kind}_{side}::<A, B>(s)"
            if kind == "is":
                upstream = f"Sum.is{wrapper}_map"
                lean = f"{side}Map"
                expected = observation
                wrong = f"|obs|::is_{other}::<A, B>(s)"
                case = "Inl"
            else:
                upstream = f"Sum.get{wrapper}?_map"
                lean = f"get{wrapper}Map"
                expected = f"map_optional::<{parameter}, {result}>({function}, {observation})"
                wrong = f"|obs|::none::<{result}>()"
                case = present
            refusal = (f"cannot prove ensures contract for `{name}` in the case `{case}`",
                       "no available equality proves the stated Identity")
            controls = [NegativeControl(f"        {expected});", f"        {wrong});", refusal)]
            if kind == "get":
                # Both functions have the same type and can return different payloads.
                functions = "(f: A -> C) -> (g: B -> D) -> "
                statement = (functions + f"|proof|::Identity::<|opt|::Optional<{result}>>(\n"
                             + f"        |obs|::get_{side}::<C, D>(|sum|::map::<A, B, C, D>(f, g, s)),\n"
                             + f"        {expected});")
                changed = f"(other: {parameter} -> {result}) -> " + statement.replace(
                    f">({function}, {observation})", f">(other, {observation})")
                controls.append(NegativeControl(statement, changed, refusal))
            controls.extend(missing_sum_cases(name, "A, B, C, D"))
            yield Port(upstream, "SumObservers", f"SumObservers.{lean}", controls, source_directory="Sum",
                       source_name="map_observations.omg", source_dependencies=("operations.omg", "observations.omg"),
                       replay=False)

    # Applying either inverse declaration to a sum unfolds to its double-swap equation.
    double_swap = next(port for port in sum_ports() if port.name == "Sum.swap_swap")
    for name, wrapper in [("swap_leftInverse", "leftInverse"), ("swap_rightInverse", "rightInverse")]:
        yield replace(double_swap, name=f"Sum.{name}", lean_file="MathlibSumSwap",
                      lean_theorem=f"MathlibSumSwap.{wrapper}", mathlib_module="Mathlib.Data.Sum.Basic")


def sum_getter_ports():
    for side, opposite, output, other, level, other_level in [
        ("left", "right", "A", "B", "u", "v"), ("right", "left", "B", "A", "v", "u"),
    ]:
        for case, var, payload in [("inl", "a", "A"), ("inr", "b", "B"), ("swap", "s", "")]:
            name = f"get_{side}_{case}"
            refusal = (f"cannot prove ensures contract for `{name}`", "no available equality proves the stated Identity")
            observed = f"|obs|::get_{side}::<A, B>(|sum|::{case}::<A, B>({var}))"
            if case == "swap":
                expected = f"|obs|::get_{opposite}::<A, B>(s)"
                goal = f"|obs|::get_{side}::<B, A>(|sum|::swap::<A, B>(s)), "
                changes = [(goal + expected, goal + f"|obs|::none::<{other}>()")]
            elif payload == output:
                changes = [(observed + f", |obs|::some::<{output}>({var})", observed + f", |obs|::none::<{output}>()")]
            else:
                # Give both sides the input's payload type. Returning Some(value) is well typed and false.
                original = (f"Type<{level}> =\n    |proof|::Identity::<|opt|::Optional<{output}>>("
                            + observed + f", |obs|::none::<{output}>())")
                common = observed.replace("A, B", f"{payload}, {payload}")
                wrong = (f"Type<{other_level}> =\n    |proof|::Identity::<|opt|::Optional<{payload}>>("
                         + common + f", |obs|::some::<{payload}>({var}))")
                changes = [(original, wrong)]
            controls = [NegativeControl(before, after, refusal) for before, after in changes]
            if case == "swap":
                controls.extend(missing_sum_cases(name, "A, B"))
            yield Port(f"Sum.get{side.title()}?_{case}", "SumGetters", f"SumGetters.{side}{case.title()}", controls,
                       source_directory="Sum", source_name="get_laws.omg",
                       source_dependencies=("observations.omg", "operations.omg"), replay=False)


def mathlib_product_map_ports():
    module = "Mathlib.Data.Prod.Basic"
    # LeftInverse and RightInverse here both unfold to swap (swap p) = p for every p.
    double_swap = next(port for port in product_ports() if port.name == "Prod.swap_swap")
    for name, wrapper in [("swap_leftInverse", "swapLeftInverse"), ("swap_rightInverse", "swapRightInverse")]:
        yield replace(double_swap, name=f"Prod.{name}", lean_file="MathlibProductMaps",
                      lean_theorem=f"MathlibProductMaps.{wrapper}", mathlib_module=module)

    for name, machine, wrapper, args, binders, lhs, rhs, changes, axioms in [
        ("Prod.map_apply'", "map_apply_pair", "mapApplyPair", "A, B, C, D", "(f: A -> C) -> (g: B -> D) -> ",
         "|prod|::map::<A, B, C, D>(f, g, p)", "|prod|::make::<C, D>(f(|prod|::first::<A, B>(p)), g(|prod|::second::<A, B>(p)))",
         [("A -> C", "(f(", "(other("), ("B -> D", ", g(", ", other(")], ()),
        ("Function.Semiconj.swap_map", "swap_map", "swapMap", "A, B", "(f: A -> A) -> (g: B -> B) -> ",
         "|prod|::swap::<A, B>(|prod|::map::<A, B, A, B>(f, g, p))",
         "|prod|::map::<B, A, B, A>(g, f, |prod|::swap::<A, B>(p))",
         [("A -> A", ", f,", ", other,"), ("B -> B", "(g,", "(other,")], ("Quot.sound",)),
    ]:
        result = "C, D" if machine == "map_apply_pair" else "B, A"
        equality = binders + f"|proof|::Identity::<|prod|::Pair<{result}>>(\n        {lhs},\n        "
        original = equality + rhs + ");"
        reason = "no available equality proves the stated Identity"
        branch_error = (f"cannot prove ensures contract for `{machine}` in the case `Mk`", reason)
        controls = [NegativeControl(original, f"(other: {domain}) -> " + equality + rhs.replace(old, new) + ");",
                                    branch_error) for domain, old, new in changes]
        header = f"ensures {machine}_statement::<{args}>(p)\n{{\n"
        controls.append(NegativeControl(header + "    transition p { |prod|::Pair::Mk { first, second } -> {} }",
                                        header, (f"cannot prove ensures contract for `{machine}`:", reason)))
        yield Port(name, "MathlibProductMaps", f"MathlibProductMaps.{wrapper}", controls, source_directory="Prod",
                   source_name="mathlib_map.omg", source_dependencies=("operations.omg",), mathlib_module=module,
                   axiom_dependencies=axioms, replay=False)


def boolean_parameters(arity):
    return ", ".join(f"b{i}: bool" for i in range(arity))


def boolean_ports():
    names_by_arity = (
        (0, "not_false not_true"),
        (1, "and_false and_not_self and_self and_true false_and false_or not_and_self not_not "
            "not_or_self or_false or_not_self or_self or_true true_and true_or"),
        (2, "and_self_left and_self_right or_comm or_self_left or_self_right"),
        (3, "and_left_comm and_right_comm or_assoc or_left_comm or_right_comm"),
    )
    xor_by_arity = (
        (1, "false_xor not_xor_self true_xor xor_false xor_not_self xor_self xor_true"),
        (2, "not_xor not_xor_not xor_comm xor_not"),
        (3, "and_xor_distrib_left and_xor_distrib_right xor_assoc xor_left_comm xor_right_comm"),
    )
    iff_by_arity = (
        (1, "eq_false_imp_eq_true eq_true_imp_eq_false"),
        (2, "and_eq_false_iff and_eq_false_imp and_eq_left_iff_imp and_eq_right_iff_imp "
            "and_eq_true_iff coe_false_iff_false coe_false_iff_true coe_iff_coe coe_true_iff_false "
            "eq_and_self eq_iff_iff eq_self_and eq_self_or not_eq_eq_eq_not not_eq_not not_inj_iff "
            "not_not_eq or_eq_false_iff or_eq_left_iff_imp or_eq_true_iff"),
        (3, "xor_left_inj xor_right_inj"),
    )
    propext_only = {
        "and_eq_true_iff",
        "eq_iff_iff",
        "not_eq_eq_eq_not",
        "not_eq_not",
        "not_not_eq",
    }
    for source, groups in (("law.omg", names_by_arity), ("xor.omg", xor_by_arity), ("iff.omg", iff_by_arity)):
        for arity, names in groups:
            for name in names.split():
                prefix = f"public machine {name}({boolean_parameters(arity)})\nensures "
                diagnostic = (f"cannot prove ensures contract for exit from {name} at statement",)
                controls = [NegativeControl(prefix + "(", prefix + "!(", diagnostic)]
                if name == "and_xor_distrib_left":
                    controls.append(NegativeControl(
                        "ensures ((b0 && (b1 != b2)) == ((b0 && b1) != (b0 && b2)))",
                        "ensures ((b0 && (b1 != b2)) == ((b0 && b1) || (b0 && b2)))",
                        diagnostic,
                    ))
                if name in ("not_xor_not", "or_eq_true_iff"):
                    axioms = ("propext", "Quot.sound")
                elif name in propext_only:
                    axioms = ("propext",)
                else:
                    axioms = ()
                yield Port(
                    f"Bool.{name}", "BoolConnectives", name, controls, source_directory="Bool.connectives",
                    source_name=source, compiled_boolean_form="equation", replay=False,
                    axiom_dependencies=axioms,
                )

    for form, names in (
        ("implications", "and_not_eq_right_iff_and eq_and_not_self eq_not_self_and eq_not_self_or "
                         "eq_or_not_self eq_or_self not_and_eq_left_iff_and not_or_eq_left_iff_and "
                         "or_eq_right_iff_imp or_not_eq_right_iff_and"),
        ("contrapositive", "and_or_inj_left_iff and_or_inj_right_iff"),
    ):
        for name in names.split():
            yield Port(f"Bool.{name}", "BoolConnectives", name, [], source_directory="Bool.connectives",
                       source_name="implications.omg", compiled_boolean_form=form, replay=False)


@lru_cache(maxsize=2)
def compiled_statements(report):
    by_name = {}
    for line in report.splitlines():
        row = json.loads(line)
        name = row["name"]
        if name in by_name:
            raise RuntimeError(f"Duplicate compiled Lean statement for {name}")
        by_name[name] = row
    return by_name


def compiled_statement(port, report):
    row = compiled_statements(report).get(port.name)
    if row is None or tuple(row["axioms"]) != port.axiom_dependencies:
        raise RuntimeError(f"Missing Lean statement or unexpected axioms for {port.name}: {row}")
    return row


def check_boolean_statement(port, report, source):
    row = compiled_statement(port, report)
    parameters = boolean_parameters(row["arity"])
    left, right = row["left"], row["right"]
    if port.compiled_boolean_form == "equation":
        header = f"public machine {port.lean_theorem}({parameters})\nensures ({left} == {right})"
        if source.count(header + "\n{") != 1:
            raise RuntimeError(f"Omega statement differs from Lean for {port.name}: {row}")
        return port.controls

    if port.compiled_boolean_form == "implications":
        backward = ("backward", right, left)
    elif port.compiled_boolean_form == "contrapositive":
        backward = ("backward_contrapositive", f"(!{left})", f"(!{right})")
    else:
        raise RuntimeError(f"Unknown Boolean statement form: {port.compiled_boolean_form}")
    controls = []
    for direction, premise, conclusion in (("forward", left, right), backward):
        machine = f"{port.lean_theorem}_{direction}"
        signature = f"public machine {machine}({parameters})\nrequires {premise}\nensures "
        header = signature + conclusion
        if source.count(header + "\n{") != 1:
            raise RuntimeError(f"Omega {direction} implication differs from Lean for {port.name}: {row}")
        controls.append(NegativeControl(header, signature + f"(!{conclusion})",
                                        (f"cannot prove ensures contract for exit from {machine} at statement",)))
    return controls


def interval_control(machine, original, replacement, reason="no available equality"):
    return NegativeControl(original, replacement, (f"cannot prove ensures contract for `ico_{machine}`", reason))


def list_prefix_port(source, name, wrapper, machine, changes, axioms):
    lean_file, module = source
    controls = [NegativeControl(before, after, (f"cannot prove ensures contract for `{machine}`",))
                for before, after in changes]
    return Port(f"List.{name}", lean_file, wrapper, controls, source_directory="Mathlib.List.takeD",
                mathlib_module=module, axiom_dependencies=axioms, replay=False)


def padded_prefix_ports():
    source = ("MathlibListTakeD", "Mathlib.Data.List.TakeDrop")
    yield list_prefix_port(source, "takeD_length", "paddedLength", "take_d_length", [
        ("length::<T>(take_d::<T>(n, xs, pad)), n)", "length::<T>(take_d::<T>(n, xs, pad)), length::<T>(xs))"),
        ("take_d_length::<T>(prev, tail_of::<T>(xs), pad);", ""),
    ], ())
    yield list_prefix_port(source, "takeD_left", "paddedLeft", "take_d_left", [
        ("take_d::<T>(length::<T>(xs), append::<T>(xs, ys), pad), xs)",
         "take_d::<T>(length::<T>(xs), append::<T>(xs, ys), pad), ys)"),
        ("take_d_left::<T>(tail, ys, pad);", ""),
    ], ("propext",))
    signature = "public machine take_d_eq_take<T>(prefix: List<T>, suffix: List<T>, pad: T)"
    statement = (signature + "\nensures |proof|::Identity::<List<T>>(\n"
                 "    take_d::<T>(length::<T>(prefix), append::<T>(prefix, suffix), pad),\n"
                 "    take::<T>(length::<T>(prefix), append::<T>(prefix, suffix)))")
    unconstrained = statement.replace("pad: T)", "pad: T, n: Nat)").replace("length::<T>(prefix)", "n")
    yield list_prefix_port(source, "takeD_eq_take", "paddedEqTake", "take_d_eq_take", [
        (statement, statement.replace("take::<T>(length::<T>(prefix)", "take::<T>(length::<T>(suffix)")),
        (statement, unconstrained),
        ("    take_d_left::<T>(prefix, suffix, pad);\n", ""),
        ("    take_left::<T>(prefix, suffix);\n", ""),
    ], ())


def list_boolean_quantifier_ports():
    def change(machine, old, new):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`",
                                          "no available equality proves the stated Identity"))
    scan = change("test_cons", "stamp::<A>(decide(a), a, test::<A>(decide, xs)))",
                  "stamp::<A>(negate::<A>(decide(a)), a, test::<A>(decide, xs)))")
    witness = change("find_pass", "head_pass::<A>(first_pass::<A>(xs))", "head_pass::<A>(xs)")
    original_list = change("recover_input", "append::<A>(before_pass::<A>(xs), first_pass::<A>(xs)), xs",
                           "first_pass::<A>(xs), xs")
    found = change("pass_found", "some_pass::<A>(passed_at::<A>(p)), yes::<A>()",
                   "some_pass::<A>(failed_at::<A>(p)), yes::<A>()")
    missed = change("failed_member", "all_pass::<A>(failed_at::<A>(p)), no::<A>()",
                    "all_pass::<A>(passed_at::<A>(p)), no::<A>()")
    no_failure = change("all_without_failure", "negate::<A>(some_pass::<A>(invert::<A>(xs)))",
                 "some_pass::<A>(invert::<A>(xs))")
    for name, wrapper, controls in [
        ("all_iff_forall_prop", "allForall", [scan, no_failure, missed, witness, original_list]),
        ("any_iff_exists_prop", "anyExists", [scan, witness, original_list, found]),
        ("any_of_mem", "anyOfMember", [scan, found]),
    ]:
        yield Port("List." + name, "MathlibListBooleanQuantifiers", "ListBooleanQuantifiers." + wrapper,
                   controls, mathlib_module="Mathlib.Data.Bool.AllAny", source_directory="List.map",
                   source_name="quantifiers.omg", source_dependencies=("law.omg",),
                   axiom_dependencies=("propext", "Quot.sound"), replay=False)


def list_fold_duality_ports():
    def false(machine, old, new):
        return NegativeControl(old, new, (f"mathematical declaration `{machine}`", "TypeMismatch"))
    def port(name, theorem, source, checks):
        group = {"fold_reverse.omg": ("law.omg", "folds.omg"), "folds.omg": ("law.omg",),
                 "fold_duality.omg": ("law.omg", "folds.omg", "fold_fusion.omg")}
        axioms = ("propext", "Quot.sound") if theorem == "reverse" else ("propext",)
        return Port("List." + name, "MathlibListFoldDuality", "ListFoldDuality." + theorem, checks,
                    mathlib_module="Mathlib.Data.List.Fold", source_directory="List.map", source_name=source,
                    source_dependencies=group[source], axiom_dependencies=axioms, replay=False)
    last = ", reverse_from::<A>(xs,|seq|::nil::<A>())) ="
    yield port("foldl_cons_nil", "reverse", "fold_reverse.omg", [
        false("reverse_fold", last, ", xs) ="),
        false("reverse_fold", last, ", reverse_from::<A>(xs,xs)) =")])
    assoc = "eq(f(f(a,b),c),f(a,f(b,c)))"
    def need_assoc(machine, rest):
        return false(machine, assoc + rest, "eq(f(f(a,b),c),f(f(a,b),c))" + rest)
    result = "eq(f(foldl::<A,A>(f,a,xs),b), f(a,foldr::<A,A>(f,b,xs))) ="
    yield port("foldl1_eq_foldr1", "associative", "folds.omg", [
        need_assoc("associative_fold", ",\n    induction:"),
        false("associative_fold", result, result.replace("f(a,foldr", "f(b,foldr"))])
    for name, theorem, machine, law, correct, changed in [
        ("foldl_eq_foldr_of_commute", "central", "central_accumulator", "central", "eq(f(b,x), f(x,b))", "eq(f(b,x), f(b,x))"),
        ("foldl_eq_foldr", "commutative", "commutative_fold", "comm", "eq(f(a,b), f(b,a))", "eq(f(a,b), f(a,b))"),
    ]:
        yield port(name, theorem, "fold_duality.omg", [
            need_assoc(machine, ",\n    b: A,\n    " + law + ":"),
            false(machine, correct + ",\n    induction:", changed + ",\n    induction:")])
    right_law = "eq(L(L(b,a),h), L(L(b,h),a))"
    left_law = "eq(R(a,R(h,b)), R(h,R(a,b)))"
    suffix = ",\n    a: A,\n    b: B,\n    h: A"
    right = false("right_actions", right_law + suffix, right_law.replace("L(L(b,h),a)", "L(L(b,a),h)") + suffix)
    left = false("left_actions", left_law + suffix, left_law.replace("R(h,R(a,b))", "R(a,R(h,b))") + suffix)
    for name, theorem, machine, law, before, after in [
        ("foldl_cons_eq_apply_foldl", "leftCons", "left_cons", right, "L(|folds|::foldl::<A,B>(L,b,xs),a)", "|folds|::foldl::<A,B>(L,b,xs)"),
        ("foldr_cons_eq_foldr_apply", "rightCons", "right_cons", left, "|folds|::foldr::<A,B>(R,R(a,b),xs)", "|folds|::foldr::<A,B>(R,b,xs)"),
        ("foldl_flip_eq_foldr", "leftFlipped", "left_duality", left, "|folds|::foldr::<A,B>(R,b,xs)", "b"),
        ("foldr_flip_eq_foldl", "rightFlipped", "right_duality", right, "|folds|::foldl::<A,B>(L,b,xs)", "b"),
    ]:
        yield port(name, theorem, "fold_duality.omg", [law, false(machine, ", " + before + ") =", ", " + after + ") =")])


def list_map_ports():
    def equation(name, original, replacement, axioms=(), case=None, arguments=None):
        refusal = f"cannot prove ensures contract for `{name}`"
        if case:
            refusal += f" in the case `{case}`"
        controls = [NegativeControl(original, replacement, (refusal, "no available equality proves the stated Identity"))]
        if arguments:
            call = f"{name}::<{arguments}>(tail);"
            controls.extend((
                NegativeControl(call, "", (f"cannot prove ensures contract for `{name}` in the case `Cons`",)),
                NegativeControl(call, call.replace("(tail)", "(xs)"), ("not a field of the dispatched case",)),
            ))
        return Port(f"List.{name}", "ListMap", f"ListMap.{name}", controls,
                    source_directory="List.map", axiom_dependencies=axioms, replay=False)

    yield equation(
        "map_nil",
        "(f: A -> B) -> |proof|::Identity::<List<B>>(\n        map::<A, B>(f, nil::<A>()),\n        nil::<B>());",
        "(f: A -> B) -> (ys: List<B>) -> |proof|::Identity::<List<B>>(\n        map::<A, B>(f, nil::<A>()),\n        ys);",
    )
    yield equation("map_cons", "        cons::<B>(f(a), map::<A, B>(f, xs)));", "        map::<A, B>(f, xs));")
    yield equation("map_append", "        append::<B>(map::<A, B>(f, xs), map::<A, B>(f, ys)));",
                   "        map::<A, B>(f, xs));", ("propext",), case="Nil", arguments="u, v, A, B")
    yield equation("map_id", "        xs);", "        nil::<A>());", ("propext", "Quot.sound"), case="Cons", arguments="u, A")
    yield equation("map_map", "        map::<A, C>(compose::<A, B, C>(g, f), xs));",
                   "        nil::<C>());", ("propext",), case="Cons", arguments="u, v, w, A, B, C")


def list_map_consumer_ports():
    mapped = "|list|::map::<A, B>(f, xs)"
    for name, machine, wrapper, expected, wrong, case, axioms in [
        ("map_singleton", "map_singleton", "mapSingleton", "singleton::<B>(f(a))", "|list|::nil::<B>()", None, ()),
        ("head?_map", "head_map", "headMap", "map_optional::<A, B>(f, head_optional::<A>(xs))",
         "|opt|::Optional::None", "Cons", ()),
        ("map_tail?", "map_tail_optional", "mapTailOptional", f"tail_optional::<B>({mapped})",
         "|opt|::Optional::None", "Cons", ()),
        ("map_tail", "map_tail", "mapTail", f"tail::<B>({mapped})", mapped, "Cons", ("propext",)),
        ("map_concat", "map_concat", "mapConcat", f"concat::<B>({mapped}, f(a))", mapped, "Nil", ("propext",)),
    ]:
        refusal = f"cannot prove ensures contract for `{machine}`"
        wrong_result = refusal if not case else f"{refusal} in the case `{case}`"
        controls = [NegativeControl(f"        {expected});", f"        {wrong});",
                                    (wrong_result, "no available equality proves the stated Identity"))]
        if case:
            start = f"ensures {machine}_statement::<A, B>(xs)\n{{\n    transition xs {{\n"
            empty = "        |list|::List::Nil -> {},\n"
            controls.append(NegativeControl(start + empty, start, ("match over `List` does not cover `List::Nil`",)))
        if machine == "map_concat":
            citation = "map_concat::<u, v, A, B>(tail);"
            controls.extend((
                NegativeControl(citation, "", (f"{refusal} in the case `Cons`",)),
                NegativeControl(citation, citation.replace("(tail)", "(xs)"), ("not a field of the dispatched case",)),
            ))
        yield Port(f"List.{name}", "ListMap", f"ListMap.{wrapper}", controls, source_directory="List.map",
                   source_name="consumers.omg", source_dependencies=("law.omg",), axiom_dependencies=axioms,
                   replay=False)


def list_flatten_ports():
    def law(name, wrapper, changes, axioms=("propext",)):
        controls = [NegativeControl(before, after, (f"cannot prove ensures contract for `{name}`",))
                    for before, after in changes]
        return Port(f"List.{name}", "ListFlatten", wrapper, controls, source_directory="List.flatten",
                    axiom_dependencies=axioms, replay=False)

    yield law("flatten_nil", "flattenNil", [
        ("Identity::<List<T>>(flatten::<T>(empty_list::<List<T>>()), empty_list::<T>())",
         "Identity::<List<List<T>>>(flatten::<List<T>>(empty_list::<List<List<T>>>()), "
         "singleton::<List<T>>(empty_list::<T>()))"),
    ], ())
    yield law("flatten_cons", "flattenCons", [
        ("tail: rows }), append::<T>(row, flatten::<T>(rows))",
         "tail: rows }), append::<T>(flatten::<T>(rows), row)"),
    ], ())
    yield law("flatten_singleton", "flattenSingleton", [
        ("singleton::<List<T>>(row)), row)", "singleton::<List<T>>(row)), append::<T>(row, row))"),
        ("    append_nil::<T>(row);\n", ""),
    ])
    yield law("flatten_append", "flattenAppend", [
        ("append::<T>(flatten::<T>(left), flatten::<T>(right))",
         "append::<T>(flatten::<T>(right), flatten::<T>(left))"),
        ("        flatten_append::<T>(tail, right);\n", ""),
        ("        append_assoc::<T>(head, flatten::<T>(tail), flatten::<T>(right));\n", ""),
    ])
    yield law("flatten_concat", "flattenConcat", [
        ("append::<T>(flatten::<T>(rows), last))", "flatten::<T>(rows))"),
        ("    flatten_append::<T>(rows, singleton::<List<T>>(last));\n", ""),
        ("    flatten_singleton::<T>(last);\n", ""),
    ])
    yield law("flatten_flatten", "flattenFlatten", [
        ("flatten::<T>(map_flatten::<T>(stacks)))", "empty_list::<T>())"),
        ("        flatten_append::<T>(head, flatten::<List<T>>(tail));\n", ""),
        ("        flatten_flatten::<T>(tail);\n", ""),
    ])


def list_slice_ports():
    core = ("ListSlices", "")
    mathlib = ("MathlibListSlices", "Mathlib.Data.List.TakeDrop")
    yield list_prefix_port(core, "drop_drop", "dropDrop", "drop_drop", [
        ("drop_count::<T>(j, xs)), drop_count::<T>(plus(j, i), xs)",
         "drop_count::<T>(j, xs)), drop_count::<T>(j, xs)"),
        ("drop_drop::<T>(i, prev, tail_of::<T>(xs));", ""),
    ], ("propext",))
    yield list_prefix_port(core, "take_append_drop", "takeAppendDrop", "take_append_drop", [
        ("take::<T>(n, xs), drop_count::<T>(n, xs)), xs)",
         "take::<T>(n, xs), drop_count::<T>(n, xs)), drop_count::<T>(n, xs))"),
        ("take_append_drop::<T>(prev, tail);", ""),
    ], ())
    yield list_prefix_port(core, "take_append_length", "takeAppendLength", "take_left", [
        ("take::<T>(length::<T>(xs), append::<T>(xs, ys)), xs)",
         "take::<T>(length::<T>(xs), append::<T>(xs, ys)), ys)"),
        ("take_left::<T>(tail, ys);", ""),
    ], ("propext",))
    yield list_prefix_port(core, "drop_append_length", "dropAppendLength", "drop_append_length", [
        ("drop_count::<T>(length::<T>(xs), append::<T>(xs, ys)), ys)",
         "drop_count::<T>(length::<T>(xs), append::<T>(xs, ys)), xs)"),
        ("drop_append_length::<T>(tail, ys);", ""),
    ], ("propext", "Quot.sound"))
    yield list_prefix_port(core, "drop_length_add_append", "dropLengthAddAppend", "drop_length_add_append", [
        ("plus(length::<T>(xs), i), append::<T>(xs, ys)), drop_count::<T>(i, ys)",
         "plus(length::<T>(xs), i), append::<T>(xs, ys)), ys"),
        ("    drop_drop::<T>(i, length::<T>(xs), append::<T>(xs, ys));\n", ""),
        ("    drop_append_length::<T>(xs, ys);\n", ""),
    ], ("propext", "Quot.sound"))
    yield list_prefix_port(core, "tail_drop", "tailDrop", "tail_drop", [
        ("drop_count::<T>(Nat::Succ { prev: n }, xs))", "drop_count::<T>(n, xs))"),
        ("tail_drop_comm::<T>(xs, n);", ""),
    ], ("propext",))
    yield list_prefix_port(mathlib, "drop_take_append_drop", "dropTakeAppendDrop", "drop_take_append_drop", [
        ("drop_count::<T>(plus(m, n), xs)), drop_count::<T>(m, xs)", "drop_count::<T>(plus(m, n), xs)), xs"),
        ("    drop_drop::<T>(n, m, xs);\n", ""),
        ("    take_append_drop::<T>(n, drop_count::<T>(m, xs));\n", ""),
    ], ("propext",))
    yield list_prefix_port(mathlib, "tail_drop_eq_drop_tail", "tailDropComm", "tail_drop_comm", [
        ("tail_of::<T>(drop_count::<T>(n, xs)), drop_count::<T>(n, tail_of::<T>(xs))",
         "tail_of::<T>(drop_count::<T>(n, xs)), drop_count::<T>(n, xs)"),
        ("tail_drop_comm::<T>(tail_of::<T>(xs), prev);", ""),
    ], ("propext", "Classical.choice", "Quot.sound"))


def list_interval_port(name, wrapper, controls, axioms=("propext",)):
    return Port(f"List.Ico.{name}", "MathlibListIntervals", wrapper, controls,
                source_directory="Mathlib.List.Ico", mathlib_module="Mathlib.Data.List.Intervals",
                axiom_dependencies=axioms, replay=False)


def interval_ports():
    zero = "Nat::Zero"
    empty = "ensures |proof|::Identity::<NatList>(ico(n, m), NatList::Nil)"
    eq_zero = f"|proof|::Identity::<Nat>(sub(m, n), {zero})"
    eq_empty = "|proof|::Identity::<NatList>(ico(n, m), NatList::Nil)"
    le_left = "|proof|::Identity::<Nat>(m, plus(n, a))"
    le_right = "|proof|::Identity::<Nat>(l, plus(m, b))"
    nil_false = interval_control("eq_nil_of_le", empty, empty.replace("NatList::Nil", "NatList::Cons { head: n, tail: NatList::Nil }"))
    nil_premise = interval_control("eq_nil_of_le", f"requires {eq_zero}\n", "")
    yield list_interval_port("eq_nil_of_le", "intervalNilOfLe", [nil_false, nil_premise])
    # The reverse implication is the preceding eq_nil_of_le machine.
    yield list_interval_port("eq_empty_iff", "intervalEmptyIff", [
        interval_control("le_of_empty", "ensures " + eq_zero, "ensures " + eq_zero.replace(zero, "Nat::Succ { prev: Nat::Zero }")),
        interval_control("le_of_empty", f"requires {eq_empty}\n", ""), nil_false, nil_premise,
    ])
    yield list_interval_port("eq_cons", "intervalCons", [
        interval_control("eq_cons", "head: n, tail: ico(", "head: m, tail: ico("),
        interval_control("eq_cons", "requires |proof|::Identity::<Nat>(sub(m, n), Nat::Succ { prev: sub(m, Nat::Succ { prev: n }) })\n", ""),
    ], axioms=("propext", "Classical.choice", "Quot.sound"))
    yield list_interval_port("pred_singleton", "intervalPredSingleton", [
        interval_control("pred_singleton", "head: pred(m),", "head: m,"),
        interval_control("pred_singleton", "requires |proof|::Identity::<Nat>(Nat::Succ { prev: pred(m) }, m)\n", ""),
    ])
    yield list_interval_port("append_consecutive", "intervalAppend", [
        interval_control("append_consecutive", "append(ico(n, m), ico(m, l)), ico(n, l)", "append(ico(n, m), ico(m, l)), ico(n, m)"),
        interval_control("append_consecutive", f"requires {le_left}, {le_right}", f"requires {le_right}"),
        interval_control("append_consecutive", f"requires {le_left}, {le_right}", f"requires {le_left}"),
    ], axioms=("propext", "Classical.choice", "Quot.sound"))
    yield list_interval_port("succ_top", "intervalSuccTop", [
        interval_control("succ_top", "append(ico(n, m), NatList::Cons { head: m,", "append(ico(n, m), NatList::Cons { head: n,"),
        interval_control("succ_top", f"requires {le_left}\n", "",
                         "a cited law's premise is not established at its citation"),
    ], axioms=("propext", "Classical.choice", "Quot.sound"))
    yield list_interval_port("zero_bot", "intervalZeroBot", [
        interval_control("zero_bot", "ico(Nat::Zero, n), range_from(Nat::Zero, n))",
                         "ico(Nat::Zero, n), range_from(Nat::Zero, Nat::Succ { prev: n }))"),
        interval_control("zero_bot", "ico(Nat::Zero, n), range_from(Nat::Zero, n))",
                         "ico(Nat::Zero, n), range_from(Nat::Succ { prev: Nat::Zero }, n))"),
    ], axioms=())
    add_result = "shift(ico(n, m), k, Nat::Zero), ico(plus(n, k), plus(m, k))"
    yield list_interval_port("map_add", "intervalMapAdd", [
        interval_control("map_add", add_result, add_result.replace("plus(n, k)", "n")),
        interval_control("map_add", add_result, add_result.replace("plus(m, k)", "m")),
        interval_control("shift_roundtrip", "    ico_map_add(n, m, k);\n", ""),
    ])
    sub_result = "shift(ico(n, m), Nat::Zero, k), ico(sub(n, k), sub(m, k))"
    yield list_interval_port("map_sub", "intervalMapSub", [
        interval_control("map_sub", sub_result, sub_result.replace("sub(n, k)", "n")),
        interval_control("map_sub", sub_result, sub_result.replace("sub(m, k)", "m")),
        interval_control("map_sub", "requires |proof|::Identity::<Nat>(n, plus(k, d))\n", ""),
        interval_control("shift_roundtrip", "    ico_map_sub(plus(n, k), plus(m, k), k, n);\n", ""),
    ], axioms=("propext", "Quot.sound"))


def natural_product_port(name, lean_theorem, original, false_conclusion, citation, axioms=()):
    diagnostic = (f"cannot prove ensures contract for `{name}`", "no available equality")
    return Port(
        f"Nat.{name}", "NatMultiplication", lean_theorem,
        [NegativeControl(original, false_conclusion, diagnostic), NegativeControl(citation, "", diagnostic)],
        source_directory="Nat.multiplication", axiom_dependencies=axioms, replay=False,
    )


def natural_power_port(name, wrapper, operands, citation=None, axioms=()):
    machine = name.replace("'", "_prime")
    diagnostic = (f"cannot prove ensures contract for `{machine}`",)
    left, right = operands
    original = f"ensures |proof|::Identity::<Nat>({left}, {right})"
    false = f"ensures |proof|::Identity::<Nat>({left}, Nat::Zero)"
    controls = [NegativeControl(original, false, diagnostic)]
    if citation:
        controls.append(NegativeControl(citation, "", diagnostic))
    return Port(f"Nat.{name}", "NatPowers", wrapper, controls, source_directory="Nat.multiplication",
                axiom_dependencies=axioms, replay=False)


def natural_add_cancellation_ports():
    zero = "|nat|::Nat::Zero"
    def succ(term):
        return f"|nat|::Nat::Succ {{ prev: {term} }}"
    def add(left, right):
        return f"|nat|::add({left}, {right})"
    def sub(left, right):
        return f"|difference|::sub({left}, {right})"
    def equal(left, right):
        return f"|proof|::Identity::<|nat|::Nat>({left}, {right})"
    def refusal(machine, original, replacement, reason="no available equality proves the stated Identity"):
        return NegativeControl(original, replacement, (f"cannot prove ensures contract for `{machine}`", reason))
    def port(name, wrapper, controls, axioms=()):
        return Port(f"Nat.{name}", "NatAddCancellation", wrapper, controls, source_name="add_cancel.omg",
                    source_directory="Nat.multiplication", source_dependencies=("law.omg", "subtraction.omg"),
                    axiom_dependencies=axioms, replay=False)

    one = succ(zero)
    for name, wrapper, left, right, citation, axioms in [
        ("add_zero", "addZero", add("n", zero), "n", None, ()),
        ("add_one", "addOne", add("n", one), succ("n"), None, ()),
        ("add_succ", "addSucc", add("n", succ("m")), succ(add("n", "m")), None, ()),
        ("one_add", "oneAdd", add(one, "n"), succ("n"), f"|nat|::add_comm({one}, n);", ()),
        ("one_add_sub_one", "oneAddSubOne", sub(add(one, "n"), one), "n",
         f"|difference|::add_sub_cancel_left({one}, n);", ("propext",)),
    ]:
        controls = [refusal(name, equal(left, right), equal(left, succ(right)))]
        if citation:
            controls.append(refusal(name, citation, ""))
        yield port(name, wrapper, controls, axioms)

    for side, summed_a, summed_b, subtract_args in [
        ("left", add("k", "a"), add("k", "b"), ["k, a", "k, b"]),
        ("right", add("a", "k"), add("b", "k"), ["a, k", "b, k"]),
    ]:
        name = f"add_{side}_cancel"
        sums, values = equal(summed_a, summed_b), equal("a", "b")
        forward = f"requires {sums}\nensures {values}"
        missing_premise = "a cited law's premise is not established at its citation"
        premise = refusal(name, forward, f"ensures {values}", missing_premise)
        result = refusal(name, forward, f"requires {sums}\nensures {equal('a', succ('b'))}")
        controls = [premise, result]
        for args in subtract_args:
            controls.append(refusal(name, f"|difference|::add_sub_cancel_{side}({args});", "", missing_premise))
        controls.append(refusal(name, f"chain_equality(a, {sub(summed_b, 'k')}, b);", ""))
        yield port(name, f"add{side.title()}Cancel", controls, ("propext",))

        reverse_name = f"add_{side}_of_equal"
        reverse = f"requires {values}\nensures {sums}"
        yield port(name + "_iff", f"add{side.title()}CancelIff", [
            premise, result,
            refusal(reverse_name, reverse, f"ensures {sums}"),
            refusal(reverse_name, reverse, f"requires {values}\nensures {equal(summed_a, succ(summed_b))}"),
        ], ("propext",))


def natural_equivalence_ports():
    zero, one = "|nat|::Nat::Zero", "one()"
    twice = "|nat|::mul(two(), n)"
    def succ(value):
        return f"|nat|::Nat::Succ {{ prev: {value} }}"
    def wrong(machine, left, right, changed):
        equation = f"|proof|::Identity::<|nat|::Nat>({left}, {right})"
        return NegativeControl(equation, f"|proof|::Identity::<|nat|::Nat>({left}, {changed})",
                               (f"cannot prove ensures contract for `{machine}`", "no available equality proves"))
    def port(name, wrapper, controls):
        return Port("Equiv." + name, "MathlibNaturalEquivalences", "NaturalEquivalences." + wrapper, controls,
                    source_directory="Nat.multiplication", source_name="natural_equivalences.omg",
                    source_dependencies=("law.omg",), mathlib_module="Mathlib.Logic.Equiv.Nat",
                    axiom_dependencies=("propext", "Quot.sound"), replay=False)

    pair, summed = "boolProdNatEquivNat", "natSumNatEquivNat"
    pair_forward, sum_forward, recovered = [], [], []
    for case, tag, opposite, value, changed in [
        ("even", zero, one, twice, succ(twice)), ("odd", one, zero, succ(twice), twice),
    ]:
        encoded = f"encode({tag}, n)"
        pair_forward.append(wrong(f"encode_{case}", encoded, value, changed))
        sum_forward.append(wrong(f"encode_sum_{case}", f"encode_sum({tag}, n)", value, changed))
        recovered.extend([wrong(f"decode_{case}", f"parity({encoded})", tag, opposite),
                          wrong(f"decode_{case}", f"half({encoded})", "n", succ("n"))])
    yield port(pair + "_apply", "pairApply", pair_forward)
    yield port(summed + "_apply", "sumApply", sum_forward)
    yield port(pair + "._proof_1", "pairLeft", recovered)
    yield port(pair + "._proof_3", "pairLeftCurried", recovered)
    yield port(pair + "._proof_4", "pairRight", [
        wrong("round_trip", "encode(parity(n), half(n))", "n", succ("n")),
        NegativeControl("next_encoding(parity(prev), half(prev)); ", "",
                        ("cannot prove ensures contract for `round_trip`", "no available equality proves")),
    ])
    for name, wrapper, prefix in [(pair, "pairSymm", "pair"), (summed, "sumSymm", "sum")]:
        tag = wrong(prefix + "_coordinates", f"{prefix}_tag(n)", "parity(n)", "toggle(parity(n))")
        if prefix == "sum":
            # The tag lemma and the registered conjunction share one equation.
            tag = replace(tag, original=tag.original + ",", replacement=tag.replacement + ",")
        payload = wrong(prefix + "_coordinates", f"{prefix}_payload(n)", "half(n)", succ("half(n)"))
        yield port(name + "_symm_apply", wrapper, [tag, payload])


def integer_associated_port():
    def equal(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def changed(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))

    forward, reverse = "associate_of_equal_magnitudes", "equal_magnitudes_of_associate"
    magnitudes = equal("a", "b")
    controls = [changed(forward, f"requires {magnitudes}\n", "")]
    parts = [equal(f"{part}(act(u, s), a)", f"{part}(t, b)") for part in ("positive", "negative")]
    for part in ("positive", "negative"):
        witness = equal(f"{part}(act(unit_between(s, t), s), a)", f"{part}(t, b)")
        controls.append(changed(forward, witness, witness.replace("unit_between(s, t)", "|nat|::Nat::Zero")))
    requires = "requires " + ",\n        ".join(parts)
    for part in parts:
        controls.append(changed(reverse, requires, "requires " + part, "a cited law's premise is not established"))
    controls.append(changed(reverse, "ensures " + magnitudes + "\n{\n    magnitude_from_parts",
                            "ensures " + equal("a", "|nat|::Nat::Succ { prev: b }") + "\n{\n    magnitude_from_parts"))
    return Port("Int.natAbs_eq_iff_associated", "MathlibIntAssociated", "IntAssociated.magnitudeIff", controls,
                source_directory="Nat.multiplication", source_name="integer_associated.omg",
                source_dependencies=("law.omg",), mathlib_module="Mathlib.Data.Int.Associated",
                axiom_dependencies=("propext", "Classical.choice"), replay=False)


def natural_square_root_ports():
    module = "Mathlib.Data.Nat.Sqrt"
    one, zero = "|sqrt|::one()", "|nat|::Nat::Zero"
    def succ(x):
        return f"|sqrt|::next({x})"
    def root(x):
        return f"|sqrt|::root({x})"
    def add(a, b):
        return f"|nat|::add({a}, {b})"
    def square(x):
        return f"|nat|::mul({x}, {x})"
    def power(x):
        return f"|nat|::pow({x}, {succ(one)})"
    def eq(x, y):
        return f"|proof|::Identity::<|nat|::Nat>({x}, {y})"
    def result(machine, x, y, following=""):
        original = "ensures " + eq(x, y) + following
        replacement = "ensures " + eq(x, succ(y)) + following
        return NegativeControl(original, replacement, (f"cannot prove ensures contract for `{machine}`",
                                                       "no available equality proves"))
    def missing(machine, before, after):
        return NegativeControl(before, after, (f"cannot prove ensures contract for `{machine}`", "a cited law's premise"))
    fi = "|order|::floor_input(k, r)"
    fn = root(fi)
    one_step = f"|sqrt|::choose(|sqrt|::gap(n), {zero}, {one})"
    controls = {
        "root_zero": result("root_zero", root(zero), zero),
        "root_one": result("root_one", root(one), one),
        "root_two": result("root_two", root(succ(one)), one),
        "monotone": result("monotone", root(add("n", "d")), add(root("n"), "|order|::root_gain(n, d)")),
        "successor_bound": result("successor_bound", succ(root("n")), add(root(succ("n")), one_step)),
        "below_three": result("below_three", succ(succ(one)), add(fi, "g")),
        "root_of_zero": result("root_of_zero", root("n"), zero),
        "root_one_lt_two": result("root_one_lt_two", succ(root("n")), succ(one)),
        "self_factor": result("self_factor", square("n"), add("n", succ("d"))),
        "initial_square": result("initial_square", add(square("k"), "r"), add(square("k"), "r")),
    }
    room = eq("|sqrt|::twice(k)", add("g", "r"))
    for kind, family, operation in [("product", "square", square), ("power", "power", power)]:
        at, after = "at_" + kind, "after_" + kind
        controls[at] = result(at, root(operation("k")), "k")
        floor_claim = eq(root(add(operation("k"), "r")), "k")
        controls[after] = NegativeControl(f"requires {room}\nensures {floor_claim}", "ensures " + floor_claim,
                                          (f"cannot prove ensures contract for `{after}`", "a cited law's premise"))
        for name, conclusion in [("lower_" + family, eq(fi, add(operation(fn), "r"))),
                                 ("upper_" + family, eq(operation(succ(fn)), add(succ(fi), "g")))]:
            claim = "ensures " + conclusion
            controls[name] = missing(name, f"requires {room}\n" + claim, claim)
        witness, use = family + "_witness", family + "_of_witness"
        observed = f"|sqrt|::square_value({zero}, {root('n')})" if family == "square" else power(root("n"))
        controls[witness] = result(witness, observed, "n", "\n{}")
        premise = eq(operation("k"), "n")
        claim = "ensures " + eq(operation(root("n")), "n")
        controls[use] = missing(use, f"requires {premise}\n" + claim, claim)
        forward, reverse = "bound_" + kind, kind + "_bound"
        controls[forward] = result(forward, fi, add(operation("a"), add("|order|::square_gain(a, d)", "r")))
        premise = eq("n", add(operation("a"), "d"))
        conclusion = eq(root("n"), add("a", f"|order|::root_gain({square('a')}, d)"))
        controls[reverse] = NegativeControl(f"requires {premise}\nensures {conclusion}", "ensures " + conclusion,
                                            (f"cannot prove ensures contract for `{reverse}`", "a cited law's premise"))

    # Removing a defining interval bound produces an input from the next square.
    # Removing the zero-root condition admits any nonzero square.
    claim = "ensures " + eq(fi, zero) + "\n{\n    |order|::floor_root"
    before = "requires " + room + ",\n        " + eq(fn, zero) + "\n" + claim
    controls["at_zero_interval"] = missing("at_zero_interval", before, "requires " + room + "\n" + claim)
    claim = "ensures " + eq(square(succ("k")), add(succ(add(square("k"), "r")), "g"))
    controls["normalize_upper_gap"] = missing("normalize_upper_gap", f"requires {room}\n" + claim, claim)

    gap_controls = {}
    for name, x, y in [("root_below_input", succ("n"), add(root(succ(succ("n"))), "deficit(n)")),
                       ("root_at_most_input", "n", add(root("n"), "root_allowance(n)")),
                       ("logarithm_lower", f"|nat|::pow({succ(one)}, {one})", succ(one)),
                       ("logarithm_upper", f"|nat|::pow({succ(one)}, {succ(one)})", add(succ(succ(one)), one))]:
        gap_controls[name] = [result(name, x, y)]
    for machine, first, second in [("left_factor", "k", add("k", "d")), ("right_factor", add("k", "d"), "k")]:
        premise = eq("n", f"|nat|::mul({first}, {second})")
        gap_controls[machine] = [missing(machine, "requires " + premise + "\n", "")]
    for machine, left, right in [
        ("no_integer_between", eq("t", add("m", succ("d"))), eq(succ("m"), add("t", succ("e")))),
        ("no_square_between", eq("|sqrt|::twice(m)", add("g", succ("q"))), eq(square("t"), add(square("m"), succ("q")))),
        ("no_power_between", eq("|sqrt|::twice(m)", add("g", succ("q"))), eq(power("t"), add(power("m"), succ("q")))),
    ]:
        before = f"requires {left},\n        {right}\n"
        gap_controls[machine] = [missing(machine, before, f"requires {keep}\n") for keep in (left, right)]
    for name in ["floor_upper_sum", "next_square_bound"]:
        header = f"public machine {name}(k: |nat|::Nat, r: |nat|::Nat, g: |nat|::Nat)\n"
        gap_controls[name] = [missing(name, header + "requires " + room + "\n", header)]

    order_controls = {}
    for machine, before, after in [
        ("exclude_opposite", "le, a, b, F, opposite));", "le, b, a, F, opposite));"),
        ("strict_of_exclusion", "retain_back::<u, v, A>(le, a, b)), no);", "retain_back::<u, v, A>(le, b, a)), no);"),
    ]:
        order_controls[machine] = NegativeControl(before, after, (f"mathematical declaration `{machine}`",
                                                                 "ArgumentTypeMismatch"))

    def port(suffix, wrapper, methods):
        name = "Nat." + suffix
        if "." in suffix:
            name = f"_private.{module}.0.{name}"
        machines = methods.split()
        directory = "Nat.multiplication"
        source = "natural_square_roots.omg"
        dependencies = ("law.omg", "subtraction.omg", "integer_sqrt.omg", "square_order.omg")
        if machines[0] in gap_controls:
            selected = [c for m in machines for c in gap_controls[m]]
            source = "natural_square_gaps.omg"
            dependencies += ("natural_square_roots.omg",)
        elif machines[0] in order_controls:
            selected = [order_controls[m] for m in machines]
            directory, source, dependencies = "LinearOrder.complement", "law.omg", ()
        else:
            selected = [controls[m] for m in machines]
        axioms = ("propext", "Classical.choice", "Quot.sound")
        if suffix == "log2_two":
            axioms = ("propext", "Quot.sound")
        elif machines[0] in order_controls:
            axioms = ("propext",)
        return Port(name, "MathlibNaturalSqrt", "NaturalSqrt." + wrapper, selected, source_directory=directory,
                    source_name=source, source_dependencies=dependencies, mathlib_module=module,
                    axiom_dependencies=axioms, replay=False)

    yield port("sqrt_zero", "sqrt_zero", "root_zero")
    yield port("sqrt_one", "sqrt_one", "root_one")
    yield port("sqrt_two", "sqrt_two", "root_two")
    yield port("sqrt_le_sqrt", "sqrt_le_sqrt", "monotone")
    yield port("sqrt_succ_le_succ_sqrt", "sqrt_succ_le_succ_sqrt", "successor_bound")
    yield port("le_three_of_sqrt_eq_one", "le_three_of_sqrt_eq_one", "below_three")
    yield port("sqrt_eq_zero", "sqrt_eq_zero", "at_zero_interval root_of_zero")
    yield port("sqrt_pos", "sqrt_pos", "at_zero_interval root_of_zero")
    yield port("sqrt_one._simp_1_1", "sqrt_one_simp1_1", "lower_square upper_square after_product")
    yield port("sqrt_zero._simp_1_1", "sqrt_zero_simp1_1", "lower_square upper_square after_product")
    yield port("sqrt_two._simp_1_1", "sqrt_two_simp1_1", "lower_square upper_square after_product")
    yield port("sqrt_add_eq._proof_1_1", "sqrt_add_eq_proof1_1", "normalize_upper_gap")
    yield port("sqrt_add_eq._proof_1_2", "sqrt_add_eq_proof1_2", "initial_square")
    yield port("sqrt_eq_zero._proof_1_1", "sqrt_eq_zero_proof1_1", "at_zero_interval")
    yield port("sqrt_eq_zero._proof_1_2", "sqrt_eq_zero_proof1_2", "root_of_zero")
    yield port("le_three_of_sqrt_eq_one._proof_1_1", "le_three_of_sqrt_eq_one_proof1_1", "root_one_lt_two")
    yield port("sqrt_lt_self._proof_1_1", "sqrt_lt_self_proof1_1", "self_factor")
    yield port("lt_succ_sqrt'", "lt_succ_sqrtPow", "upper_power")
    yield port("sqrt_le'", "sqrt_lePow", "lower_power")
    yield port("sqrt_eq", "sqrt_eq", "at_product")
    yield port("sqrt_add_eq", "sqrt_add_eq", "after_product")
    yield port("eq_sqrt", "eq_sqrt", "lower_square upper_square after_product")
    yield port("exists_mul_self", "exists_mul_self", "square_of_witness square_witness")
    yield port("le_sqrt", "le_sqrt", "bound_product product_bound")
    yield port("sqrt_lt", "sqrt_lt", "bound_product product_bound")
    yield port("sqrt_mul_sqrt_lt_succ", "sqrt_mul_sqrt_lt_succ", "lower_square")
    yield port("succ_le_succ_sqrt", "succ_le_succ_sqrt", "upper_square")
    yield port("sqrt_lt._simp_1_2", "sqrt_lt_simp1_2", "bound_product product_bound")
    yield port("sqrt_eq'", "sqrt_eqPow", "at_power")
    yield port("sqrt_add_eq'", "sqrt_add_eqPow", "after_power")
    yield port("eq_sqrt'", "eq_sqrtPow", "lower_power upper_power after_power")
    yield port("exists_mul_self'", "exists_mul_selfPow", "power_of_witness power_witness")
    yield port("le_sqrt'", "le_sqrtPow", "bound_power power_bound")
    yield port("sqrt_lt'", "sqrt_ltPow", "bound_power power_bound")
    yield port("sqrt_mul_sqrt_lt_succ'", "sqrt_mul_sqrt_lt_succPow", "lower_power")
    yield port("succ_le_succ_sqrt'", "succ_le_succ_sqrtPow", "upper_power")
    yield port("sqrt_lt'._simp_1_2", "sqrt_ltPow_simp1_2", "bound_power power_bound")
    yield port("add_one_sqrt_le_of_ne_zero", "add_one_sqrt_le_of_ne_zero", "root_below_input")
    yield port("sqrt_lt_self", "sqrt_lt_self", "root_below_input")
    yield port("sqrt_le_self", "sqrt_le_self", "root_at_most_input")
    yield port("sqrt_le_add", "sqrt_le_add", "floor_upper_sum")
    yield port("le_sqrt_of_eq_mul", "le_sqrt_of_eq_mul", "left_factor right_factor")
    yield port("log2_two", "log2_two", "logarithm_lower logarithm_upper")
    yield port("not_exists_sq", "not_exists_sq", "no_square_between")
    yield port("not_exists_sq'", "not_exists_sqPow", "no_power_between")
    yield port("not_exists_sq._proof_1_1", "not_exists_sq_proof1_1", "no_integer_between")
    yield port("sqrt_succ_le_succ_sqrt._proof_1_1", "sqrt_succ_le_succ_sqrt_proof1_1", "next_square_bound")
    yield port("sqrt_lt._simp_1_1", "sqrt_lt_simp1_1", "exclude_opposite strict_of_exclusion")
    yield port("sqrt_lt'._simp_1_1", "sqrt_ltPow_simp1_1", "exclude_opposite strict_of_exclusion")


def partial_subtraction_ports():
    module = "Mathlib.Data.Nat.PSub"
    zero, ty = "|nat|::Nat::Zero", "|nat|::Nat"
    def succ(n):
        return f"|nat|::Nat::Succ {{ prev: {n} }}"
    def eq(a, b):
        return f"|proof|::Identity::<{ty}>({a}, {b})"
    def result(machine, a, b, wrong):
        return NegativeControl("ensures " + eq(a, b), "ensures " + eq(a, wrong),
                               (f"cannot prove ensures contract for `{machine}`", "no available equality proves"))
    def missing(machine, a, b, reason="a cited law's premise"):
        return NegativeControl("requires " + eq(a, b) + "\n", "", (f"cannot prove ensures contract for `{machine}`", reason))
    advanced, past = "|nat|::add(k, n)", f"|nat|::add({succ('m')}, k)"
    present, absent = f"psub({advanced}, n)", f"psub(m, {past})"
    none, some_zero = "none()", f"some({zero})"
    checks = {
        "pred_zero": result("pred_zero", f"ppred({zero})", none, some_zero),
        "pred_succ": result("pred_succ", f"ppred({succ('n')})", "some(n)", none),
        "sub_zero": result("sub_zero", f"psub(m, {zero})", "some(m)", none),
        "sub_succ": result("sub_succ", f"psub(m, {succ('n')})", "bind_pred(psub(m, n))", "psub(m, n)"),
        "pred_default": result("pred_default", "|difference|::pred(n)", "get_or_zero(ppred(n))", "ppred(n)"),
        "sub_default": result("sub_default", "|difference|::sub(m, n)", "get_or_zero(psub(m, n))", "psub(m, n)"),
        "sub_add": result("sub_add", "psub(m, |nat|::add(n, k))", "bind_sub(psub(m, n), k)", "psub(m, n)"),
        "pred_is_none": missing("pred_is_none", "ppred(n)", none, "no available equality proves"),
        "none_is_pred": missing("none_is_pred", "n", zero, "no available equality proves"),
        "pred_is_some": missing("pred_is_some", "ppred(n)", "some(m)", "no available equality proves"),
        "some_is_pred": missing("some_is_pred", succ("m"), "n", "no available equality proves"),
        "pred_of_positive": result("pred_of_positive", f"ppred({succ('k')})", f"some(|difference|::pred({succ('k')}))", none),
        "in_range": result("in_range", present, "some(k)", none),
        "out_of_range": result("out_of_range", absent, none, some_zero),
        "sub_of_in_range": result("sub_of_in_range", present, f"some(|difference|::sub({advanced}, n))", none),
        "present_value": missing("present_value", present, "some(t)"),
        "cannot_be_none": missing("cannot_be_none", present, none),
        "cannot_be_some": missing("cannot_be_some", absent, "some(t)"),
        "disjoint": missing("disjoint", none, "some(k)"),
        "guarded_definition": result("guarded_definition", "guarded(m, n)", "choose(|difference|::sub(n, m), some(|difference|::sub(m, n)), none())",
                                     "choose(|difference|::sub(n, m), none(), some(|difference|::sub(m, n)))"),
        "guarded_present": result("guarded_present", f"guarded({advanced}, n)", present, none),
        "guarded_absent": result("guarded_absent", f"guarded(m, {past})", absent, some_zero),
    }
    def port(name, wrapper, methods, axioms):
        upstream = f"_private.{module}.0.Nat.{name}" if "._proof_" in name else "Nat." + name
        return Port(upstream, "MathlibPartialSubtraction", "PartialSubtraction." + wrapper,
                    [checks[m] for m in methods.split()], source_directory="Nat.multiplication",
                    source_name="partial_subtraction.omg", source_dependencies=("law.omg", "subtraction.omg"),
                    mathlib_module=module, axiom_dependencies=axioms, replay=False)
    yield port("ppred_eq_none", "ppred_eq_none", "pred_is_none none_is_pred", ('propext',))
    yield port("ppred_eq_none._simp_1", "ppred_eq_none_simp_1", "pred_is_none none_is_pred", ('propext',))
    yield port("ppred_eq_pred", "ppred_eq_pred", "pred_of_positive", ())
    yield port("ppred_eq_some", "ppred_eq_some", "pred_is_some some_is_pred", ())
    yield port("ppred_eq_some._simp_1", "ppred_eq_some_simp_1", "pred_is_some some_is_pred", ('propext',))
    yield port("ppred_succ", "ppred_succ", "pred_succ", ())
    yield port("ppred_zero", "ppred_zero", "pred_zero", ())
    yield port("pred_eq_ppred", "pred_eq_ppred", "pred_default", ())
    yield port("psub'.eq_1", "psubGuarded_eq_1", "guarded_definition", ())
    yield port("psub'_eq_psub", "psubGuarded_eq_psub", "guarded_present guarded_absent", ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("psub.eq_1", "psub_eq_1", "sub_zero", ())
    yield port("psub.eq_2", "psub_eq_2", "sub_succ", ())
    yield port("psub_add", "psub_add", "sub_add", ('propext', 'Quot.sound'))
    yield port("psub_eq_none", "psub_eq_none", "out_of_range cannot_be_none", ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("psub_eq_some", "psub_eq_some", "in_range present_value cannot_be_some", ('propext', 'Quot.sound'))
    yield port("psub_eq_sub", "psub_eq_sub", "sub_of_in_range", ('propext', 'Quot.sound'))
    yield port("psub_succ", "psub_succ", "sub_succ", ())
    yield port("psub_zero", "psub_zero", "sub_zero", ())
    yield port("sub_eq_psub", "sub_eq_psub", "sub_default", ())
    yield port("psub_eq_none._proof_1_1", "psub_eq_none_proof_1_1", "disjoint cannot_be_some", ('propext', 'Classical.choice', 'Quot.sound'))

    symmetric = "psub_eq_some._simp_1_3"
    original = "reverse_pair::<v>(p(a), p(b), q, select));"
    wrong = "reverse_pair::<v>(p(b), p(a), q, select));"
    proof_clause = "): q = same(p, q, reverse_pair::<v>(p(a), p(b), q, choose));"
    controls = [NegativeControl(original, wrong, ("mathematical declaration `reverse_data`", "ArgumentTypeMismatch")),
                NegativeControl(proof_clause, proof_clause.replace("): q =", "): p(a) ="),
                                ("mathematical declaration `reverse_proof`", "TypeMismatch"))]
    yield Port(f"_private.{module}.0.Nat.{symmetric}", "MathlibPartialSubtraction",
               "PartialSubtraction.psub_eq_some_simp_1_3", controls, source_directory="Equality.transport",
               mathlib_module=module, axiom_dependencies=("propext",), replay=False)


def integer_square_order_ports():
    ty, zero = "|nat|::Nat", "|nat|::Nat::Zero"
    def eq(a, b):
        return f"|proof|::Identity::<{ty}>({a}, {b})"
    def square(a):
        return f"|nat|::mul({a}, {a})"
    def add(a, b):
        return f"|nat|::add({a}, {b})"
    def control(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def port(name, wrapper, controls):
        return Port("Int." + name, "MathlibIntegerSquareOrder", "IntegerSquareOrder." + wrapper, controls,
                    source_directory="Nat.multiplication", source_name="square_order.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "integer_sqrt.omg"),
                    mathlib_module="Mathlib.Data.Int.Order.Lemmas",
                    axiom_dependencies=("propext", "Classical.choice", "Quot.sound"), replay=False)
    def premise(machine, required, conclusion, reason):
        return control(machine, f"requires {required}\nensures {conclusion}", f"ensures {conclusion}", reason)
    missing = "a cited law's premise is not established"
    equality, squared = eq("a", "b"), eq(square("a"), square("b"))
    equals = [premise("equal_squares", equality, squared, "no available equality proves"),
              premise("equal_roots", squared, equality, missing)]
    yield port("natAbs_eq_iff_mul_self_eq", "eqIff", equals)

    reflected = eq("b", add("a", f"root_gain({square('a')}, d)"))
    forward = eq(square(add("a", "d")), add(square("a"), "square_gain(a, d)"))
    ordered = [control("squares_preserve_order", forward, eq(square(add("a", "d")), square("a"))),
               premise("squares_reflect_order", eq(square("b"), add(square("a"), "d")), reflected, missing)]
    yield port("natAbs_le_iff_mul_self_le", "leIff", ordered)
    yield port("natAbs_lt_iff_mul_self_lt", "ltIff", ordered + equals)

    fi = "floor_input(k, r)"
    nonnegative = eq(f"|sqrt|::neg(s, {fi})", zero)
    inside_square = eq("|sqrt|::twice(k)", add("g", "r"))
    absolute_bound = eq(f"|sqrt|::isqrt(s, {fi})", add("a", "d"))
    for operation, theorem, wrapper, power in [
        ("square", "abs_le_sqrt", "absSqrt", square("a")),
        ("power", "abs_le_sqrt_iff_sq_le", "absSqrtPow", "|nat|::pow(a, |sqrt|::next(|sqrt|::one()))"),
    ]:
        machine = operation + "_bound_of_root"
        bounds = [nonnegative, inside_square, absolute_bound]
        claim = "ensures " + eq(f"|sqrt|::pos(s, {fi})", add(power, add("square_gain(a, d)", "r")))
        full = "requires " + ",\n        ".join(bounds) + "\n" + claim
        controls = [control(machine, full, "requires " + ",\n        ".join(bounds[:i] + bounds[i+1:]) + "\n" + claim,
                            missing) for i in range(len(bounds))]
        backwards = "root_bound_of_" + operation
        positive_square = eq("|sqrt|::pos(s, n)", add(power, "d"))
        sign = eq("|sqrt|::neg(s, n)", zero)
        controls.append(control(backwards, f"requires {sign},\n        {positive_square}\n",
                                f"requires {sign}\n", missing))
        yield port(theorem, wrapper, controls)


def integer_unit_product_ports():
    module = "Mathlib.Algebra.Group.Int.Units"
    nat, zero, one = "|nat|::Nat", "|nat|::Nat::Zero", "|natural|::one()"
    def eq(a, b):
        return f"|proof|::Identity::<{nat}>({a}, {b})"
    def act(s, t):
        return f"|signed|::act({s}, {t})"
    def part(f, s, a):
        return f"|signed|::{f}({s}, {a})"
    def product(s, a, t, b, p):
        return [eq(part(f, act(s, t), f"|nat|::mul({a}, {b})"), part(f, p, one))
                for f in ("positive", "negative")]
    def omit(machine, names, assumptions, index, reason="a cited law's premise"):
        args = ", ".join(f"{a}: {nat}" for a in names.split())
        prefix = f"public machine {machine}({args})\n"
        before = prefix + "requires " + ",\n        ".join(assumptions) + "\n"
        kept = assumptions[:index] + assumptions[index+1:]
        after = prefix + ("requires " + ",\n        ".join(kept) + "\n" if kept else "")
        return NegativeControl(before, after, (f"cannot prove ensures contract for `{machine}`", reason))
    def wrong(machine, actual, expected, changed):
        return NegativeControl(eq(actual, expected), eq(actual, changed),
                               (f"cannot prove ensures contract for `{machine}`", "no available equality proves"))

    tag = "|signed|::sign(s)"
    flipped = "|signed|::flip(s)"
    positive = product("s", "a", "t", "b", zero)
    negative = product("s", "a", "t", "b", one)
    inverse = product("s", "n", "t", "m", zero)
    classify = omit("unit_coordinates", "s n t m", inverse, 0)
    self_inverse = omit("one_magnitude_is_unit", "s n", [eq("n", one)], 0)
    positive_factors = omit("positive_product", "s a t b", positive, 0)
    negative_factors = omit("negative_product", "s a t b", negative, 1)
    same = [eq("a", one), eq("b", one), eq("|signed|::sign(t)", tag)]
    opposite = same[:2] + [eq("|signed|::sign(t)", flipped)]
    multiply_same = [omit("multiply_same", "s a t b", same, i) for i in (0, 2)]
    multiply_opposite = [omit("multiply_opposites", "s a t b", opposite, i) for i in (0, 2)]
    sign_contract = ("public machine opposite_or_equal(s: |nat|::Nat, t: |nat|::Nat)\nensures "
                     + eq("|signed|::sign(t)", f"|sqrt|::choose({act('s', 't')}, {tag}, {flipped})"))
    force_same_sign = NegativeControl(sign_contract, sign_contract.split("\n")[0] + "\nensures "
                                      + eq("|signed|::sign(t)", tag),
                                      ("cannot prove ensures contract for `opposite_or_equal`", "no available equality proves"))
    compare = [classify, force_same_sign]
    sum_result = "pair_in_either_order(s, t, u, v)"
    sum_checks = [wrong("equal_unit_sums", "equal_counts(s, t, u, v)", sum_result, fixed_order)
                  for fixed_order in ["same_pair(s, t, u, v)", "same_pair(s, t, v, u)"]]
    abs_inputs = [eq(part(f, "s", "n"), part(f, "t", "m")) for f in ("positive", "negative")]
    absolute = [omit("absolute_reverse", "s n t m", abs_inputs, i) for i in (0, 1)]
    absolute.append(omit("absolute_forward", "s n m", [eq("n", "m")], 0, "no available equality proves"))
    natural = [omit("natural_unit_from_integer", "n t m", product(zero, "n", "t", "m", zero), 0),
               omit("integer_unit_from_natural", "n m", [eq("|nat|::mul(n, m)", one)], 0)]
    def port(name, wrapper, checks, axioms, private=False):
        upstream = ("_private." + module + ".0." if private else "") + "Int." + name
        return Port(upstream, "MathlibIntegerUnitProducts", "IntegerUnitProducts." + wrapper, checks,
                    source_directory="Nat.multiplication", source_name="unit_product.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "add_cancel.omg", "units.omg",
                                         "integer_associated.omg", "integer_sqrt.omg", "unit_classification.omg"),
                    mathlib_module=module, axiom_dependencies=axioms, replay=False)
    yield port("IsUnit.natAbs_eq", "IsUnit_natAbs_eq", [classify], ('propext', 'Classical.choice'))
    yield port("eq_of_mul_eq_one", "eq_of_mul_eq_one", [omit("equal_integer_factors", "s a t b", positive, 0)], ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("eq_one_or_neg_one_of_mul_eq_neg_one", "eq_one_or_neg_one_of_mul_eq_neg_one", [negative_factors], ('propext', 'Classical.choice'))
    yield port("eq_one_or_neg_one_of_mul_eq_neg_one'", "eq_one_or_neg_one_of_mul_eq_neg_oneBoth", [negative_factors], ('propext', 'Classical.choice'))
    yield port("eq_one_or_neg_one_of_mul_eq_one", "eq_one_or_neg_one_of_mul_eq_one", [positive_factors], ('propext', 'Classical.choice'))
    yield port("eq_one_or_neg_one_of_mul_eq_one'", "unitFactors", [positive_factors], ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("isUnit_add_isUnit_eq_isUnit_add_isUnit", "unitSums", [classify] + sum_checks, ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("isUnit_eq_one_or", "isUnit_eq_one_or", [classify], ('propext', 'Classical.choice'))
    yield port("isUnit_eq_or_eq_neg", "isUnit_eq_or_eq_neg", compare, ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("isUnit_iff", "isUnit_iff", [classify, self_inverse], ('propext', 'Classical.choice'))
    yield port("isUnit_iff_natAbs_eq", "isUnit_iff_natAbs_eq", [classify, self_inverse], ('propext', 'Classical.choice'))
    yield port("isUnit_mul_self", "isUnit_mul_self", [omit("unit_square", "s n t m", inverse, 0)], ('propext', 'Classical.choice'))
    yield port("isUnit_ne_iff_eq_neg", "isUnit_ne_iff_eq_neg", compare, ('propext', 'Classical.choice'))
    yield port("mul_eq_neg_one_iff_eq_one_or_neg_one", "mul_eq_neg_one_iff_eq_one_or_neg_one", [negative_factors] + multiply_opposite, ('propext', 'Classical.choice'))
    yield port("mul_eq_one_iff_eq_one_or_neg_one", "unitProductIff", [positive_factors] + multiply_same, ('propext', 'Classical.choice', 'Quot.sound'))
    yield port("natAbs_of_isUnit", "natAbs_of_isUnit", [classify], ('propext', 'Classical.choice'))
    yield port("ofNat_isUnit", "ofNat_isUnit", natural, ('propext', 'Classical.choice'))
    yield port("ofNat_isUnit._simp_1", "ofNat_isUnit_simp_1", natural, ('propext', 'Classical.choice'))
    yield port("units_natAbs", "units_natAbs", [classify], ('propext',))
    yield port("isUnit_add_isUnit_eq_isUnit_add_isUnit._proof_1_1", "classifiedSums", sum_checks, ('propext', 'Classical.choice', 'Quot.sound'), private=True)
    yield port("isUnit_iff_natAbs_eq._simp_1_1", "isUnit_iff_natAbs_eq_simp_1_1", absolute, ('propext',), private=True)
    yield port("isUnit_iff_natAbs_eq._simp_1_2", "isUnit_iff_natAbs_eq_simp_1_2", [classify, self_inverse], ('propext', 'Classical.choice'), private=True)
    yield port("ofNat_isUnit._simp_1_1", "ofNat_isUnit_simp_1_1", [classify, self_inverse], ('propext', 'Classical.choice'), private=True)


def integer_unit_classification_ports():
    module = "Mathlib.Algebra.Ring.Int.Units"
    zero, one = "|nat|::Nat::Zero", "|natural|::one()"
    def eq(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def component(name, sign, magnitude):
        return f"|signed|::{name}({sign}, {magnitude})"
    sign, product = "|signed|::act(s, t)", "|nat|::mul(n, m)"
    possible = [eq(component(p, sign, product), bound) for p, bound in [("positive", one), ("negative", zero)]]
    claim = "ensures " + eq("n", one)
    before = "requires " + ",\n        ".join(possible) + "\n" + claim
    # A positive part of one already forces the negative part to zero.
    # Give the purported product magnitude two with either sign instead.
    double = f"|nat|::Nat::Succ {{ prev: {one} }}"
    parts = [component(p, sign, product) for p in ("positive", "negative")]
    classify = []
    for bounds in ((double, zero), (zero, double)):
        altered = ",\n        ".join(eq(p, value) for p, value in zip(parts, bounds))
        classify.append(NegativeControl(before, "requires " + altered + "\n" + claim,
                                        ("cannot prove ensures contract for `unit_magnitude`", "a cited law's premise")))
    conclusion = "ensures " + eq(component("positive", "s", "n"), component("positive", "|signed|::sign(s)", one))
    both_needed = "requires " + ",\n        ".join(possible) + "\n" + conclusion
    classify.append(NegativeControl(both_needed, "requires " + possible[1] + "\n" + conclusion,
                                    ("cannot prove ensures contract for `unit_classification`", "a cited law's premise")))
    opposite = "|signed|::flip(|signed|::act(s, |signed|::flip(t)))"
    wrong_sign = NegativeControl(eq(sign, opposite), eq(sign, "|signed|::act(s, |signed|::flip(t))"),
                                 ("cannot prove ensures contract for `opposite_unit`", "no available equality proves"))
    for name, wrapper, controls in [("units_eq_one_or", "twoValues", classify),
                                    ("units_ne_iff_eq_neg", "different", classify + [wrong_sign])]:
        yield Port("Int." + name, "MathlibIntegerUnitClassification", "IntegerUnitClassification." + wrapper,
                   controls, source_directory="Nat.multiplication", source_name="unit_classification.omg",
                   source_dependencies=("law.omg", "units.omg", "subtraction.omg", "add_cancel.omg", "integer_associated.omg"),
                   mathlib_module=module, axiom_dependencies=("propext", "Classical.choice"), replay=False)

    same = "same: equal(a, b),\n    left_inv: equal(mul(x, a), e), right_inv: equal(mul(b, y), e)\n): equal(x, y)"
    project = "): equal(a, b) = same(equal(a, b), select_value"
    generic = [NegativeControl(same, same.replace("same: equal(a, b)", "same: equal(a, a)"),
                               ("mathematical declaration `inverse_unique`", "ArgumentTypeMismatch")),
               NegativeControl(project, project.replace("): equal(a, b) =", "): equal(a, x) ="),
                               ("mathematical declaration `value_projection`", "TypeMismatch"))]
    for prefix, wrapper in [("units_eq_one_or", "valueEquality"), ("units_ne_iff_eq_neg", "negativeValueEquality")]:
        yield Port(f"_private.{module}.0.Int.{prefix}._simp_1_1", "MathlibIntegerUnitClassification",
                   "IntegerUnitClassification." + wrapper, generic, source_directory="Monoid.units_ext",
                   mathlib_module=module, axiom_dependencies=("propext",), replay=False)


def integer_ordered_unit_ports():
    zero, one = "|nat|::Nat::Zero", "|sqrt|::one()"
    def succ(x):
        return f"|sqrt|::next({x})"
    def equal(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def part(name, sign, magnitude):
        return f"|unit|::{name}({sign}, {magnitude})"
    def control(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def result(machine, a, b, wrong):
        return control(machine, equal(a, b), equal(a, wrong))
    def port(name, controls, quotient=False):
        axioms = ("propext", "Classical.choice") + (("Quot.sound",) if quotient else ())
        return Port("Int." + name, "MathlibIntegerOrderedUnits", "IntegerOrderedUnits." + name, controls,
                    source_directory="Nat.multiplication", source_name="integer_unit_order.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "integer_associated.omg", "integer_sqrt.omg", "square_order.omg"),
                    mathlib_module="Mathlib.Data.Int.Order.Units", axiom_dependencies=axioms, replay=False)

    witnesses = [equal(part(p, "s", "n"), part(p, "u", one)) for p in ("positive", "negative")]
    def drop_coordinate(machine, conclusion):
        original = "requires " + ",\n        ".join(witnesses) + "\nensures " + conclusion
        return [control(machine, original, "requires " + keep + "\nensures " + conclusion, "a cited law's premise")
                for keep in witnesses]
    normalize = "|unit|::sign(s)"
    backwards = result("one_magnitude_has_unit", part("positive", "s", "n"), part("positive", normalize, one),
                       part("positive", "|unit|::flip(s)", one))
    yield port("isUnit_iff_abs_eq", drop_coordinate("unit_has_magnitude_one", equal("n", one)) + [backwards])
    two = succ(one)
    square = f"|nat|::pow(n, {two})"
    power_sign = f"signed_power(s, {two})"
    yield port("isUnit_sq", drop_coordinate("square_of_unit", equal(part("positive", power_sign, square), one)))

    both = "|unit|::act(s, s)"
    yield port("units_mul_self", [result("self_product", both, zero, one)])
    power_control = result("self_power", power_sign, zero, one)
    for name in ("units_sq", "units_pow_two"):
        yield port(name, [power_control])
    yield port("units_inv_eq_self", [result("inverse_sign", f"|unit|::unit_between(s, {zero})", normalize, "|unit|::flip(s)")])
    quotient = f"|unit|::act(s, |unit|::unit_between(t, {zero}))"
    yield port("units_div_eq_mul", [result("div_is_product", quotient, "|unit|::act(s, t)", "|unit|::flip(|unit|::act(s, t))")])
    magnitude = f"|nat|::mul({one}, {one})"
    yield port("units_coe_mul_self", [result("square_of_unit_value", part("positive", both, magnitude), one, zero),
                                     result("square_of_unit_value", part("negative", both, magnitude), zero, one)])
    yield port("units_pow_eq_pow_mod_two", [result("power_mod_two", "signed_power(s, n)", "signed_power(s, parity(n))", zero)])
    base = f"signed_power({one}, n)"
    magnitude = f"|nat|::pow({one}, n)"
    total = f"|nat|::add({part('positive', base, magnitude)}, {part('negative', base, magnitude)})"
    yield port("neg_one_pow_ne_zero", [result("negative_one_power_nonzero", total, one, zero)], True)

    three = succ(two)
    nonzero = equal("n", succ("k"))
    for op, cap, lhs in [("le_three", three, square), ("lt_four", succ(three), succ(square))]:
        bounded = equal(cap, f"|nat|::add({lhs}, g)")
        before = f"requires {bounded},\n        {nonzero}\n"
        machine = "nonzero_square_" + op
        bounds = [control(machine, before, "requires " + keep + "\n", "a cited law's premise")
                  for keep in (bounded, nonzero)]
        yield port("sq_eq_one_of_sq_" + op, bounds, True)


def integer_sqrt_ports():
    zero = "|nat|::Nat::Zero"
    def control(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def eq(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def port(name, wrapper, controls, axioms=()):
        return Port("Int." + name, "MathlibIntegerSqrt", "IntegerSqrt." + wrapper, controls,
                    source_directory="Nat.multiplication", source_name="integer_sqrt.omg",
                    source_dependencies=("law.omg", "subtraction.omg"), mathlib_module="Mathlib.Data.Int.Sqrt",
                    axiom_dependencies=axioms, replay=False)
    algebra = ("propext", "Classical.choice", "Quot.sound")
    result = eq("isqrt(s, n)", "root(pos(s, n))")
    yield port("sqrt.eq_1", "definition", [
        control("definition", result, eq("isqrt(s, n)", "root(n)")),
    ])
    result = eq(f"isqrt({zero}, square_value(s, k))", "k")
    yield port("sqrt_eq", "square", [
        control("sqrt_square", result, eq(f"isqrt({zero}, square_value(s, k))", "next(k)")),
        control("sqrt_square", "    root_of_product(k);\n}", "}"),
    ], algebra)
    signed = f"neg({zero}, isqrt(s, n))"
    yield port("sqrt_nonneg", "nonnegative", [
        control("nonnegative", eq(signed, zero), eq("neg(one(), isqrt(s, n))", zero)),
    ])
    for name, wrapper in [("sqrt_natCast", "natCast"), ("sqrt_ofNat", "ofNat")]:
        actual = f"isqrt({zero}, n)"
        yield port(name, wrapper, [control("nat_cast", eq(actual, "root(n)"), eq(actual, "next(root(n))"))])

    positive, negative = "pos(s, n)", eq("neg(s, n)", zero)
    witness, canonical = eq("square_value(t, k)", positive), eq("|nat|::mul(isqrt(s, n), isqrt(s, n))", positive)
    forward, reverse = f"requires {witness},\n        {negative}", f"requires {canonical},\n        {negative}"
    yield port("exists_mul_self", "existsSquare", [
        control("canonical_root", forward, "requires " + negative, "a cited law's premise is not established"),
        control("canonical_root", forward, "requires " + witness),
        control("square_witness", reverse, "requires " + negative),
        control("square_witness", reverse, "requires " + canonical),
        control("square_witness", eq("square_value(" + zero + ", isqrt(s, n))", positive),
                eq("square_value(" + zero + ", next(isqrt(s, n)))", positive)),
    ], algebra)


def positive_interval_ports():
    natural, sequence = "|list|::Nat", "|list|::NatList"
    zero = natural + "::Zero"
    def sub(a, b):
        return f"|list|::sub({a}, {b})"
    def equal(a, b, ty=natural):
        return f"|proof|::Identity::<{ty}>({a}, {b})"
    def control(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def port(name, wrapper, controls):
        return Port("PNat." + name, "MathlibPositiveIntervals", "PositiveIntervals." + wrapper, controls,
                    source_directory="Mathlib.List.Ico", source_name="positive_intervals.omg",
                    source_dependencies=("law.omg",), mathlib_module="Mathlib.Data.PNat.Interval",
                    axiom_dependencies=("propext", "Classical.choice", "Quot.sound"), replay=False)

    for index, (shape, machine, lo, hi, card) in enumerate([
        ("Icc", "icc", "a", "next(b)", sub("next(next(b))", "next(a)")),
        ("Ico", "ico", "a", "b", sub("next(b)", "next(a)")),
        ("Ioc", "ioc", "next(a)", "next(b)", sub("next(b)", "next(a)")),
        ("Ioo", "ioo", "next(a)", "b", sub(sub("next(b)", "next(a)"), "one()")),
        ("uIcc", "iucc", "minimum(a, b)", "next(maximum(a, b))", "next(distance(next(a), next(b)))"),
    ]):
        indices, values = f"{machine}(a, b)", f"natural_{machine}(a, b)"
        up = equal(f"|list|::shift({indices}, one(), {zero})", values, sequence)
        down = equal(f"|list|::shift({values}, {zero}, one())", indices, sequence)
        yield port(f"map_subtype_embedding_{shape}", shape + "Map", [
            control("map_" + machine, up, up.replace("one()", zero)),
        ])
        yield port(f"{shape}_eq_finset_subtype", shape + "Subtype", [
            control("subtype_" + machine, down, down.replace("one()", zero)),
        ])
        cardinality = equal(f"|list|::length({indices})", card)
        counts = [control("card_" + machine, cardinality, equal(f"|list|::length({indices})", f"next({card})"))]
        yield port("card_" + shape, shape + "Card", counts)
        yield port("card_fintype_" + shape, shape + "Fintype", counts)
        if shape != "uIcc":
            lower, upper = equal(sub(lo, "x"), zero), equal(sub("next(x)", hi), zero)
            member = equal(f"member({lo}, {hi}, x)", zero)
            premise = f"requires {lower},\n        {upper}\nensures {member}"
            controls = [
                control("bounds_" + machine, f"requires {member}\n", "", "a cited law's premise is not established"),
                control("member_" + machine, premise, f"requires {lower}\nensures {member}"),
                control("member_" + machine, premise, f"requires {upper}\nensures {member}"),
            ]
            yield port(f"instLocallyFiniteOrder._proof_{9+index}", shape + "Mem", controls)


def positive_nonzero_ports():
    module = "Mathlib.Algebra.Order.Monoid.PNat"
    zero, one = "|nat|::Nat::Zero", "|pnat|::one()"
    def equal(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def sub(a, b):
        return f"|difference|::sub({a}, {b})"
    def control(machine, old, new, reason="no available equality proves"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def port(suffix, wrapper, controls, axioms=("propext", "Classical.choice", "Quot.sound"), private=False):
        name = "PNat.equivNonZeroDivisorsNat" + suffix
        if private:
            name = f"_private.{module}.0.{name}"
        return Port(name, "MathlibNonzeroDivisors", "NonzeroDivisors." + wrapper, controls,
                    source_directory="Nat.multiplication", source_name="nonzero_divisors.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "positive_naturals.omg"),
                    mathlib_module=module, axiom_dependencies=axioms, replay=False)

    product_controls = []
    for direction, factors in [("left", "to_divisor(k), b"), ("right", "b, to_divisor(k)")]:
        original = equal(f"zero_test(|nat|::mul({factors}))", "zero_test(b)")
        product_controls.append(control("zero_product_" + direction, original, original.replace("to_divisor(k)", zero)))
    yield port("._proof_1", "divisor", product_controls)
    strict = equal(sub(one, "d"), zero)
    one_factor = equal(f"zero_test(|nat|::mul(d, {one}))", zero)
    yield port("._proof_3", "positive", [
        control("divisor_is_positive", "requires " + one_factor + "\n", "", "a cited law's premise is not established"),
        control("divisor_is_positive", f"requires {one_factor}\nensures {strict}",
                f"requires {one_factor}\nensures " + equal(sub(one, "d"), one)),
    ], ("propext", "Quot.sound"))

    for suffix, wrapper, machine, lhs, rhs, changed in [
        ("_apply_coe", "castForward", "cast_forward", "to_divisor(k)", "|pnat|::value(k)", "k"),
        ("._proof_4", "leftInverse", "left_inverse", "to_positive_index(to_divisor(k))", "k", "|pnat|::value(k)"),
        ("_symm_apply_coe", "castBackward", "cast_backward", "|pnat|::value(to_positive_index(d))", "d", "|pnat|::value(d)"),
        ("._proof_5", "rightInverse", "right_inverse", "to_divisor(to_positive_index(d))", "d", "|pnat|::value(d)"),
        ("._proof_6", "mul", "preserve_mul", "to_divisor(product_index(a, b))", "|nat|::mul(to_divisor(a), to_divisor(b))",
         "|nat|::add(to_divisor(a), to_divisor(b))"),
    ]:
        claim = "ensures " + equal(lhs, rhs)
        controls = [control(machine, claim, "ensures " + equal(lhs, changed))]
        if wrapper in ("castBackward", "rightInverse"):
            premise = "requires " + equal("d", "|pnat|::value(w)")
            reason = "a cited law's premise is not established" if wrapper == "rightInverse" else "no available equality proves"
            controls.append(control(machine, premise + "\n" + claim, claim, reason))
        yield port(suffix, wrapper, controls)

    on_indices = equal(sub("a", "b"), zero)
    on_values = equal(sub("to_divisor(a)", "to_divisor(b)"), zero)
    nonzero = equal("zero_test(d)", zero)
    for suffix, wrapper, private, pairs in [
        ("._proof_7", "le", False, [("preserve_order", on_indices, on_values), ("reflect_order", on_values, on_indices)]),
        ("._simp_2", "positiveNonzero", True, [("positive_of_nonzero", nonzero, strict), ("nonzero_of_positive", strict, nonzero)]),
    ]:
        controls = [control(machine, f"requires {premise}\nensures {result}", f"ensures {result}")
                    for machine, premise, result in pairs]
        deps = ("propext",) if private else ("propext", "Classical.choice", "Quot.sound")
        yield port(suffix, wrapper, controls, deps, private)


def positive_coercion_ports():
    module = "Mathlib.Tactic.PNatToNat"
    zero, one = "|nat|::Nat::Zero", "|pnat|::one()"
    def value(n):
        return f"|pnat|::value({n})"
    def sub(a, b):
        return f"|difference|::sub({a}, {b})"
    def eq(a, b):
        return f"|proof|::Identity::<|nat|::Nat>({a}, {b})"
    def control(machine, old, new):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`",
                                          "no available equality proves"))
    def port(name, wrapper, controls, private=False, arithmetic=False):
        upstream = f"{module}.{name}"
        if private:
            upstream = f"_private.{module}.0.{upstream}"
        return Port(upstream, "MathlibPositiveCoercions", "PositiveCoercions." + wrapper, controls,
                    source_directory="Nat.multiplication", source_name="positive_coercions.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "positive_naturals.omg"), mathlib_module=module,
                    axiom_dependencies=("propext", "Classical.choice", "Quot.sound") if arithmetic else ("propext",),
                    replay=False)

    for rel, name in [("eq", "coe_inj"), ("le", "coe_le_coe"), ("lt", "coe_lt_coe")]:
        a, b = value("a") if rel == "lt" else "a", "b"
        index, cast = (a, b), (value(a), value(b))
        if rel != "eq":
            index, cast = (sub(*index), zero), (sub(*cast), zero)
        controls = []
        for suffix, premise, conclusion in [("cast", index, cast), ("of_cast", cast, index)]:
            machine = f"{rel}_{suffix}"
            requirement = "requires " + eq(*premise) + "\n"
            result = "ensures " + eq(*conclusion)
            controls.append(control(machine, requirement + result, result))
            controls.append(control(machine, result, "ensures " + eq(conclusion[0], value(conclusion[1]))))
        yield port(name, rel + "Iff", controls)
        yield port(name + "._simp_1", rel + "Prop", controls)
        if rel == "lt":
            yield port("sub_coe._simp_1_1", "privateLt", controls, private=True)

    difference = sub(value("a"), value("b"))
    result = "ensures " + eq(f"clamp({difference})", value(sub(sub(value("a"), one), value("b"))))
    yield port("sub_coe", "subCast", [
        control("sub_cast", result, "ensures " + eq(f"clamp({difference})", difference)),
        control("sub_cast", f"    pred_difference({value('a')}, {value('b')});", ""),
    ], arithmetic=True)
    adjusted = value(sub(sub("a", one), "b"))
    for suffix, wrapper, machine, condition, left in [
        ("2", "whenLt", "sub_when_lt", value("w"), sub("a", "b")),
        ("3", "whenNotLt", "sub_when_not_lt", zero, one),
    ]:
        required = "requires " + eq(sub("a", "b"), condition) + "\n"
        conclusion = "ensures " + eq(left, adjusted)
        yield port("sub_coe._proof_1_" + suffix, wrapper, [
            control(machine, required + conclusion, conclusion),
            control(machine, conclusion, "ensures " + eq(left, value(adjusted))),
        ], private=True, arithmetic=True)


def positive_natural_ports():
    zero = "|nat|::Nat::Zero"
    def control(machine, old, new):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`",
                                          "no available equality proves"))
    def port(name, wrapper, controls):
        equiv = name.startswith("Equiv.")
        return Port(name, "MathlibPositiveNaturals", "PositiveNaturals." + wrapper, controls,
                    source_directory="Nat.multiplication", source_name="positive_naturals.omg",
                    source_dependencies=("law.omg", "subtraction.omg"),
                    mathlib_module="Mathlib.Data.PNat.Equiv" if equiv else "Mathlib.Order.SuccPred.PNat",
                    axiom_dependencies=("Quot.sound",) if equiv else ("propext",), replay=False)

    for name, wrapper, machine, before, after in [
        ("Equiv.pnatEquivNat_apply", "forward", "forward_is_pred", "forward(k), |difference|::pred(value(k))",
         "forward(k), value(k)"),
        ("Equiv.pnatEquivNat_symm_apply", "backward", "backward_is_succ",
         "backward(n), |nat|::Nat::Succ { prev: n }", "backward(n), n"),
        ("PNat.succ_eq_add_one", "succAddOne", "succ_eq_add_one", "order_succ(k), plus_one(k)", "order_succ(k), value(k)"),
        ("PNat.instSuccAddOrder._proof_1", "succReflexive", "successor_reflexive", "order_succ(k), order_succ(k)",
         "order_succ(k), value(k)"),
        ("PNat.instSuccOrder._proof_1", "oneNonzero", "one_is_nonzero", f"sub(one(), |nat|::add({zero}, one()))",
         f"sub(one(), |nat|::add({zero}, {zero}))"),
        ("PNat.instNoMaxOrder", "noMax", "no_maximum", "value(k) }, value(larger_index(k))",
         "value(k) }, value(k)"),
    ]:
        yield port(name, wrapper, [control(machine, before, after)])

    controls = []
    for source, target in [("succ_le", "plus_one_le"), ("plus_one_le", "succ_le")]:
        machine = f"{source}_implies_{target}"
        claim = f"{target}(a, b), {zero}"
        controls.extend([control(machine, f"requires |proof|::Identity::<|nat|::Nat>({source}(a, b), {zero})\n", ""),
                         control(machine, f"ensures |proof|::Identity::<|nat|::Nat>({claim})",
                                 f"ensures |proof|::Identity::<|nat|::Nat>({target}(b, a), {zero})")])
    yield port("PNat.instSuccOrder._proof_2", "compareSelf", controls)


def first_prime_ports():
    words = ["zero", "one", "two", "three", "four", "five", "six", "seven", "eight", "nine", "ten", "eleven"]
    def numeral(i):
        return words[i] + "()" if i else "|nat|::Nat::Zero"
    for rank, (prime, composite) in enumerate([(2, 1), (3, 4), (5, 4), (7, 6), (11, 10)]):
        number, index = numeral(prime), numeral(rank)
        statement = (f"is_prime({number}), one()),\n"
                     f"        |proof|::Identity::<|nat|::Nat>(prime_count({number}), {index})")
        refused = (f"cannot prove ensures contract for `rank_{words[rank]}`", "no available equality proves")
        yield Port(f"Nat.nth_prime_{words[rank]}_eq_{words[prime]}", "MathlibFirstPrimes",
                   f"FirstPrimes.rank{words[rank].title()}", [
                       NegativeControl(statement, statement.replace(number, numeral(composite)), refused),
                       NegativeControl(statement, statement.removesuffix(index + ")") + numeral(rank+1) + ")", refused),
                   ], source_directory="Nat.multiplication", source_name="prime_ranks.omg",
                   source_dependencies=("law.omg",), mathlib_module="Mathlib.Data.Nat.Prime.Nth",
                   axiom_dependencies=("propext", "Classical.choice", "Quot.sound"), replay=False)


def integer_nat_abs_ports():
    module = "Mathlib.Data.Int.NatAbs"
    zero = "|nat|::Nat::Zero"
    def missing(machine, old, new="", reason="no available equality proves the stated Identity"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))
    def port(name, wrapper, controls, axioms):
        return Port(name, "MathlibIntNatAbs", "IntNatAbs." + wrapper, controls,
                    source_directory="Nat.multiplication", source_name="integer_absolute.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "distance.omg"),
                    mathlib_module=module, axiom_dependencies=axioms, replay=False)

    original = "nat_abs_hom(p, n), nat_abs(p, n)"
    yield port("Int.natAbsHom_apply", "homApply", [
        missing("hom_apply", original, "nat_abs_hom(p, n), |difference|::sub(p, n)"),
        missing("hom_apply", original, "nat_abs_hom(p, n), |difference|::sub(n, p)"),
        missing("same_representative", "requires |proof|::Identity::<|nat|::Nat>(|nat|::add(p, m), |nat|::add(q, n))\n",
                reason="a cited law's premise is not established"),
    ], ("propext",))

    for relation, wrapper, small, large in [("ge", "Ge", "b", "a"), ("le", "Le", "a", "b")]:
        machine = f"absolute_of_{relation}"
        premise = f"requires |proof|::Identity::<|nat|::Nat>(|difference|::sub({small}, {large}), {zero})\n"
        result = f"nat_abs(a, b), |difference|::sub({large}, {small})"
        controls = [
            missing(machine, result, f"nat_abs(a, b), |difference|::sub({small}, {large})"),
            missing(machine, premise, reason="a cited law's premise is not established"),
        ]
        name = f"Int.natAbs_natCast_sub_natCast_of_{relation}"
        axioms = ("propext", "Classical.choice", "Quot.sound")
        yield port(name, "of" + wrapper, controls, axioms)
        yield port(f"_private.{module}.0.{name}._proof_1_1", "private" + wrapper, controls, axioms)


def natural_unit_ports():
    zero, one = "|nat|::Nat::Zero", "one()"
    def equal(x, y):
        return f"|proof|::Identity::<|nat|::Nat>({x}, {y})"
    def port(name, wrapper, controls):
        return Port(f"Nat.{name}", "MathlibNatUnits", f"NatUnits.{wrapper}", controls,
                    source_directory="Nat.multiplication", source_name="units.omg",
                    source_dependencies=("law.omg", "subtraction.omg", "add_cancel.omg"),
                    mathlib_module="Mathlib.Algebra.Group.Nat.Units", axiom_dependencies=("propext",), replay=False)
    def refusal(machine, old, new, reason="no available equality proves the stated Identity"):
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))

    for bundled, wrapper, machine, iff, iff_wrapper, reverse, op, unit, wrong in [
        ("units_eq_one", "unitsEqOne", "units_eq_one", "isUnit_iff", "isUnitIff",
         "one_has_inverse", "|nat|::mul", one, zero),
        ("addUnits_eq_zero", "addUnitsEqZero", "add_units_eq_zero", "isAddUnit_iff", "isAddUnitIff",
         "zero_has_add_inverse", "|nat|::add", zero, one),
    ]:
        def products(inverse):
            return [f"{op}(n, {inverse})", f"{op}({inverse}, n)"]
        inverse_equations = ", ".join(equal(value, unit) for value in products("inverse"))
        fields = ", ".join(equal(value, unit) for value in ("n", "inverse"))
        premise, conclusion = f"requires {inverse_equations}", f"ensures {fields}"
        forward = [refusal(machine, premise + "\n", "", "a cited law's premise is not established")]
        # The canonical unit supplies a counterexample to either wrong component.
        for field in ("n", "inverse"):
            false = conclusion.replace(equal(field, unit), equal(field, wrong))
            forward.append(refusal(machine, premise + "\n" + conclusion, f"requires {fields}\n{false}"))
        yield port(bundled, wrapper, forward)
        witness = ", ".join(equal(value, unit) for value in products(unit))
        reverse_controls = [refusal(reverse, f"requires {equal('n', unit)}\nensures {witness}", f"ensures {witness}")]
        for good, bad in zip(products(unit), products(wrong)):
            reverse_controls.append(refusal(reverse, f"ensures {witness}", "ensures " + witness.replace(good, bad)))
        yield port(iff, iff_wrapper, forward + reverse_controls)


def product_projection_control(field, carrier, cast):
    result = f"|prod|::{field}::<A, B>(cast_pair::<u,v,w,N,A,B>(ca, cb, n)), {cast}(n))"
    statement = (f"n: N, eq: {carrier} -> {carrier} -> |proof|::Strict<q>,\n"
                 f"    refl: (x: {carrier}) -> eq(x, x)\n): eq({result} =")
    changed = statement.replace("n: N, eq:", "n: N, other: N, eq:").replace(f", {cast}(n)) =", f", {cast}(other)) =")
    return NegativeControl(statement, changed, ("TypeMismatch",))


def product_integer_cast_ports():
    def port(name, theorem, source, controls):
        return Port("Prod." + name, "MathlibProductIntegerCast", "ProductIntegerCast." + theorem,
                    controls, mathlib_module="Mathlib.Data.Int.Cast.Prod", source_directory="Prod",
                    source_name=source, source_dependencies=("operations.omg",),
                    axiom_dependencies=("propext", "Quot.sound"), replay=False)
    # The projection law accepts either integer or natural casts as its two functions.
    for proj, field, carrier, cast in [("fst", "first", "A", "ca"), ("snd", "second", "B", "cb")]:
        yield port(proj + "_intCast", field, "natural_cast.omg", [product_projection_control(field, carrier, cast)])
    def false(old, new):
        return NegativeControl(old, new, ("TypeMismatch",))
    yield port("instAddGroupWithOne._proof_1", "fromNat", "integer_cast.omg", [
        false("ea(ia(of_nat(x)), ca(x))", "ea(ia(of_nat(x)), ia(of_nat(x)))"),
        false("eb(ib(of_nat(x)), cb(x))", "eb(ib(of_nat(x)), ib(of_nat(x)))")])
    for number, theorem, left, right, changed_left, changed_right, lhs in [
        (2, "fromNeg", "neg_a(ca(succ(x)))", "neg_b(cb(succ(x)))", "ca(succ(x))", "cb(succ(x))",
         "|prod|::make::<A,B>(ia(neg_succ(x)), ib(neg_succ(x)))"),
        (3, "subtract", "add_a(a, neg_a(c))", "add_b(b, neg_b(d))", "add_a(a, c)", "add_b(b, d)",
         "|prod|::make::<A,B>(sub_a(a, c), sub_b(b, d))"),
        (4, "zeroScalar", "zero_a", "zero_b", "a", "b",
         "|prod|::make::<A,B>(int_a(z, a), int_b(z, b))"),
        (5, "succScalar", "add_a(int_a(of_nat(x), a), a)", "add_b(int_b(of_nat(x), b), b)", "int_a(of_nat(x), a)", "int_b(of_nat(x), b)",
         "|prod|::make::<A,B>(int_a(of_nat(succ(x)), a), int_b(of_nat(succ(x)), b))"),
        (6, "negScalar", "neg_a(int_a(of_nat(succ(x)), a))", "neg_b(int_b(of_nat(succ(x)), b))", "int_a(of_nat(succ(x)), a)", "int_b(of_nat(succ(x)), b)",
         "|prod|::make::<A,B>(int_a(neg_succ(x), a), int_b(neg_succ(x), b))"),
        (7, "cancelNeg", "zero_a", "zero_b", "a", "b",
         "|prod|::make::<A,B>(add_a(neg_a(a), a), add_b(neg_b(b), b))"),
    ]:
        def result(a, b):
            return f"): ep({lhs},\n      |prod|::make::<A,B>({a}, {b})) ="
        original = result(left, right)
        yield port(f"instAddGroupWithOne._proof_{number}", theorem, "integer_cast.omg", [
            false(original, result(changed_left, right)), false(original, result(left, changed_right))])


def product_natural_cast_ports():
    def false(old, new):
        return NegativeControl(old, new, ("TypeMismatch",))
    def port(name, theorem, controls):
        return Port("Prod." + name, "MathlibProductNaturalCast", "ProductNaturalCast." + theorem,
                    controls, mathlib_module="Mathlib.Data.Nat.Cast.Prod", source_directory="Prod",
                    source_name="natural_cast.omg", source_dependencies=("operations.omg",),
                    axiom_dependencies=("propext", "Quot.sound"), replay=False)
    for proj, field, carrier, cast in [("fst", "first", "A", "ca"), ("snd", "second", "B", "cb")]:
        yield port(proj + "_natCast", field, [product_projection_control(field, carrier, cast)])
        numeral = (f"|prod|::{field}::<A, B>(cast_pair::<u,v,w,N,A,B>(ca, cb, succ(succ(k)))), "
                   f"{cast}(succ(succ(k))))")
        yield port(proj + "_ofNat", field + "Numeral", [false(numeral, numeral.replace(
            f", {cast}(succ(succ(k))))", f", {cast}(succ(k)))"))])
    yield port("instAddMonoidWithOne._proof_1", "zeroCast", [
        false("left: ea(ca(z), zero_a)", "left: ea(ca(z), ca(z))"),
        false("right: eb(cb(z), zero_b)", "right: eb(cb(z), cb(z))")])
    pair = "|prod|::make::<A,B>(add_a(ca(n), one_a), add_b(cb(n), one_b))) ="
    yield port("instAddMonoidWithOne._proof_2", "successorCast", [
        false(pair, pair.replace("add_a(ca(n), one_a)", "ca(n)")),
        false(pair, pair.replace("add_b(cb(n), one_b)", "cb(n)"))])


def nonzero_natural_cast_ports():
    module = "Mathlib.Data.Nat.Cast.NeZero"
    def false(old, new):
        return NegativeControl(old, new, ("ArgumentTypeMismatch",))
    cast_ne = false("is_zero: eq(x, zero)", "is_zero: eq(zero, zero)")
    reflect = false("same: eqn(n, z)", "same: eqn(n, n)")
    zero = false("cast_zero: eqr(cast(z), zero), F: |proof|::Strict<w>,\n    nonzero:",
                 "cast_zero: eqr(zero, zero), F: |proof|::Strict<w>,\n    nonzero:")
    positive = false("nonzero: eq(n, z) -> F, absurd: F -> Q, witness:",
                     "nonzero: eq(n, s(z)) -> F, absurd: F -> Q, witness:")
    stronger_bound = false("absurd: F -> Q, witness: (k: N) -> eq(n, s(k)) -> Q",
                           "absurd: F -> Q, witness: (k: N) -> eq(n, s(s(k))) -> Q")
    order_axioms = ("propext", "Classical.choice", "Quot.sound")
    for name, wrapper, controls, axioms in [
        ("NeZero.natCast_ne", "cast_ne", [cast_ne], ()),
        ("NeZero.of_neZero_natCast", "reflect_nonzero", [reflect, zero], ()),
        ("NeZero.one_le", "one_le", [positive, stronger_bound], order_axioms),
        ("NeZero.pos_of_neZero_natCast", "positive_of_cast", [reflect, zero, positive, stronger_bound], ()),
        (f"_private.{module}.0.NeZero.one_le._proof_1_1", "private_one_le", [positive, stronger_bound], order_axioms),
    ]:
        yield Port(name, "MathlibNonzeroNaturalCast", "NonzeroNaturalCast." + wrapper, controls,
                   mathlib_module=module, source_directory="Nat.nonzero_cast", source_name="law.omg",
                   axiom_dependencies=axioms, replay=False)


def dependent_function_cast_ports():
    def wrong_argument(machine, before, after):
        return NegativeControl(before, after, (f"mathematical declaration `{machine}`", "TypeMismatch"))
    point = ("n: N, i: I,\n    eq: fiber(i) -> fiber(i) -> |proof|::Strict<w>, "
             "refl: (x: fiber(i)) -> eq(x, x)\n"
             "): eq(pointwise::<u,v,N,I>(fiber, cast_at, n, i), cast_at(i, n))")
    apply = wrong_argument("cast_apply", point, point.replace("n: N,", "n: N, other: N,").replace(
        ", cast_at(i, n))", ", cast_at(i, other))"))
    def whole(machine, lhs, rhs):
        arguments = ("n: N,\n    eq: ((i: I) -> fiber(i)) -> ((i: I) -> fiber(i)) -> |proof|::Strict<w>,\n"
                     "    refl: (f: (i: I) -> fiber(i)) -> eq(f, f)\n")
        result = f"): eq({lhs}::<u,v,N,I>(fiber, cast_at, n), {rhs}::<u,v,N,I>(fiber, cast_at, n))"
        changed = result.replace(f"{rhs}::<u,v,N,I>(fiber, cast_at, n)", f"{rhs}::<u,v,N,I>(fiber, cast_at, other)")
        return wrong_argument(machine, arguments + result, arguments.replace("n: N,", "n: N, other: N,") + changed)
    def branch(case, carrier):
        before = (f"c: C, x: {carrier}):\n    "
                  f"eq(joined::<A,B,C>(c, |sum|::{case}::<A,B>(x)), c) = refl(c)")
        return wrong_argument(case + "_agrees", before, before.replace("c: C,", "c: C, other: C,").replace(
            "(x)), c) =", "(x)), other) ="))
    for module_type, cast in [("Nat", "natCast"), ("Int", "intCast")]:
        module = f"Mathlib.Data.{module_type}.Cast.Pi"
        wrapper = module_type + "FunctionCast"
        for name, theorem, controls in [
            ("Pi." + cast + "_apply", "applyCast", [apply]),
            ("Pi." + cast + "_def", "definition", [whole("cast_function", "pointwise", "by_index")]),
            ("Pi." + cast + "_def._simp_1", "reverseDefinition", [whole("cast_function_reverse", "by_index", "pointwise")]),
            (f"Sum.elim_{cast}_{cast}", "sumCast", [branch("inl", "A"), branch("inr", "B")]),
        ]:
            sum_elim = theorem == "sumCast"
            yield Port(name, "Mathlib" + wrapper, wrapper + "." + theorem, controls,
                       mathlib_module=module, source_directory="Sum",
                       source_name="cast_eliminator.omg" if sum_elim else "function_cast.omg",
                       source_dependencies=("operations.omg", "eliminators.omg") if sum_elim else (),
                       axiom_dependencies=("Quot.sound",) if sum_elim else (), replay=False)


def boolean_set_ports():
    module = "Mathlib.Data.Bool.Set"
    def scalar(machine, old, new):
        return NegativeControl("ensures " + old, "ensures " + new,
                               ("cannot prove ensures contract", machine))
    def generic(old, new):
        return NegativeControl(old, new, ("ArgumentTypeMismatch",))
    for name, wrapper, private_wrapper, source, controls in [
        ("Bool.univ_eq", "allBooleans", "privateUniverse", "membership.omg", [
            scalar("universe", "(x == false) || (x == true)", "x == false"),
            scalar("universe", "(x == false) || (x == true)", "x == true"),
        ]),
        ("Bool.compl_singleton", "complement", "privateComplement", "membership.omg", [
            scalar("complement", "(x != b) == (x == !b)", "(x != b) == (x == b)"),
            scalar("complement", "(x != b) == (x == !b)", "(x != b) == (x == false)"),
        ]),
        ("Bool.range_eq", "image", "privateImage", "image.omg", [
            generic("at_b: outputs(y, f(b)), left:", "at_b: outputs(y, y), left:"),
            generic("pair: (outputs(y, f(off)) -> Q)", "pair: (outputs(y, y) -> Q)"),
        ]),
    ]:
        for upstream, theorem in [(name, wrapper), (f"_private.{module}.0.{name}._proof_1_1", private_wrapper)]:
            yield Port(upstream, "MathlibBooleanSets", "BooleanSets." + theorem, controls,
                       mathlib_module=module, source_directory="Bool.sets", source_name=source,
                       axiom_dependencies=("propext", "Classical.choice", "Quot.sound"), replay=False)


def natural_type_tag_ports():
    module = "Mathlib.Algebra.Group.Nat.TypeTags"
    for name, wrapper, machine, original, false, citation in [
        ("toAdd_pow", "toAddPow", "to_add_pow", "to_add(power(x, n)), |nat|::mul(to_add(x), n)",
         "to_add(power(x, n)), |nat|::add(to_add(x), n)", "|nat|::mul_comm(n, to_add(x));"),
        ("ofAdd_mul", "ofAddMul", "of_add_mul", "of_add(|nat|::mul(a, b)), power(of_add(a), b)",
         "of_add(|nat|::mul(a, b)), |nat|::pow(of_add(a), b)", "to_add_pow(of_add(a), b);"),
    ]:
        why = (f"cannot prove ensures contract for `{machine}`", "no available equality proves the stated Identity")
        yield Port(f"Nat.{name}", "MathlibNatTypeTags", f"NatTypeTags.{wrapper}", [
            NegativeControl(original, false, why), NegativeControl(citation, "", why),
        ], source_name="type_tags.omg", source_directory="Nat.multiplication",
           source_dependencies=("law.omg",), mathlib_module=module, axiom_dependencies=("propext", "Quot.sound"), replay=False)


def superfactorial_ports():
    zero, one, two = "|nat|::Nat::Zero", "one()", "two()"
    succ = "|nat|::Nat::Succ { prev: n }"
    def equation(left, right):
        return f"ensures |proof|::Identity::<|nat|::Nat>({left}, {right})"
    def port(upstream, wrapper, machine, changes, axioms=()):
        why = (f"cannot prove ensures contract for `{machine}`", "no available equality proves the stated Identity")
        return Port(f"Nat.{upstream}", "MathlibSuperFactorial", f"SuperFactorial.{wrapper}",
                    [NegativeControl(old, new, why) for old, new in changes], source_name="superfactorial.omg",
                    source_directory="Nat.multiplication", source_dependencies=("law.omg",),
                    mathlib_module="Mathlib.Data.Nat.Factorial.SuperFactorial",
                    inventory_module="Mathlib.Data.Nat.Factorial.SuperFactorial", axiom_dependencies=axioms, replay=False)

    for upstream, wrapper, machine, left, right in [
        ("factorial.eq_1", "factorialZeroEquation", "factorial_zero", f"factorial({zero})", one),
        ("factorial.eq_2", "factorialSuccEquation", "factorial_successor", f"factorial({succ})", f"|nat|::mul({succ}, factorial(n))"),
        ("superFactorial.eq_1", "zeroEquation", "super_factorial_zero", f"super_factorial({zero})", one),
        ("superFactorial.eq_2", "succEquation", "super_factorial_successor", f"super_factorial({succ})",
         f"|nat|::mul(factorial({succ}), super_factorial(n))"),
        ("superFactorial_zero", "atZero", "super_factorial_zero", f"super_factorial({zero})", one),
        ("superFactorial_succ", "atSucc", "super_factorial_successor", f"super_factorial({succ})",
         f"|nat|::mul(factorial({succ}), super_factorial(n))"),
        ("superFactorial_one", "atOne", "super_factorial_one", f"super_factorial({one})", one),
        ("superFactorial_two", "atTwo", "super_factorial_two", f"super_factorial({two})", two),
    ]:
        yield port(upstream, wrapper, machine, [(equation(left, right), equation(left, zero))])

    for upstream, wrapper, machine, left, wrong in [
        ("prod_Icc_factorial", "prodIcc", "prod_icc_factorial", "interval_product(n)", f"interval_product({succ})"),
        ("prod_range_factorial_succ", "prodRangeFactorialSucc", "prod_range_factorial_succ",
         f"range_product(n, {one}, {one})", f"range_product(n, {one}, {zero})"),
        ("prod_range_succ_factorial", "prodRangeSuccFactorial", "prod_range_succ_factorial",
         f"range_product({succ}, {one}, {zero})", f"range_product(n, {one}, {zero})"),
    ]:
        yield port(upstream, wrapper, machine, [
            (equation(left, "super_factorial(n)"), equation(wrong, "super_factorial(n)")),
            (f"{machine}(prev);", ""),
        ], ("propext", "Classical.choice", "Quot.sound"))

    machine = "super_factorial_two_mul"
    actual = equation("super_factorial(|nat|::mul(two(), n))", "even_result(n)")
    yield port("superFactorial_two_mul", "atTwoMul", machine, [
        (actual, equation("super_factorial(n)", "even_result(n)")),
        ("|nat|::pow(odd_product(n), two())", "odd_product(n)"),
        ("super_factorial_two_mul(prev);", ""),
    ], ("propext", "Classical.choice", "Quot.sound"))
    yield port("superFactorial_four_mul", "atFourMul", "super_factorial_four_mul", [
        ("super_factorial(|nat|::mul(four(), n))", "super_factorial(|nat|::mul(two(), n))"),
        ("|nat|::mul(odd_product(|nat|::mul(two(), n)), |nat|::pow(two(), n))", "odd_product(|nat|::mul(two(), n))"),
        ("super_factorial_two_mul(|nat|::mul(two(), n));", ""),
    ], ("propext", "Classical.choice", "Quot.sound"))


def private_distance_ports():
    prefix = "_private.Mathlib.Data.Nat.Dist.0.Nat."
    zero = "|nat|::Nat::Zero"
    one = f"|nat|::Nat::Succ {{ prev: {zero} }}"
    def succ(x):
        return f"|nat|::Nat::Succ {{ prev: {x} }}"
    def add(x, y):
        return f"|nat|::add({x}, {y})"
    def sub(x, y):
        return f"|difference|::sub({x}, {y})"
    def expanded(x, y):
        return add(sub(x, y), sub(y, x))
    def identity(x, y):
        return f"|proof|::Identity::<|nat|::Nat>({x}, {y})"

    d = expanded("n", "m")
    for name, left, right, false_left, false_right, premise in [
        ("dist_add_add_left", expanded(add("k", "n"), add("k", "m")), d,
         expanded("n", add("k", "m")), d, None),
        ("dist_add_add_right", expanded(add("n", "k"), add("m", "k")), d,
         expanded(add("n", "k"), "m"), d, None),
        ("dist_eq_intro", expanded("n", "k"), expanded("l", "m"), expanded("n", "k"), expanded("n", "m"),
         identity(add("n", "m"), add("k", "l"))),
        ("dist_eq_sub_of_le", d, sub("m", "n"), d, sub("n", "m"), identity(sub("n", "m"), zero)),
        ("dist_eq_sub_of_le_right", d, sub("n", "m"), d, sub("m", "n"), identity(sub("m", "n"), zero)),
        ("dist_eq_zero", d, zero, d, one, identity("n", "m")),
        ("dist_succ_succ", expanded(succ("i"), succ("j")), expanded("i", "j"),
         expanded(succ("i"), "j"), expanded("i", "j"), None),
        ("dist_zero_left", expanded(zero, "n"), "n", expanded(zero, "n"), zero, None),
        ("dist_zero_right", expanded("n", zero), "n", expanded("n", zero), zero, None),
        ("dist_tri_left", sub("m", add(d, "n")), zero, sub("m", "n"), zero, None),
        ("dist_tri_right", sub("m", add("n", d)), zero, sub("m", "n"), zero, None),
        ("dist_tri_left'", sub("n", add(d, "m")), zero, sub("n", "m"), zero, None),
        ("dist_tri_right'", sub("n", add("m", d)), zero, sub("n", "m"), zero, None),
        ("eq_of_dist_eq_zero", "n", "m", "n", succ("m"), identity(d, zero)),
        ("dist.triangle_inequality", sub(expanded("n", "k"), add(d, expanded("m", "k"))), zero,
         sub(expanded("n", "k"), d), zero, None),
        ("dist_pos_of_ne", sub(one, expanded("i", "j")), zero, sub(one, expanded("i", "i")), zero,
         identity("|extrema|::equal_mark(i, j)", zero)),
    ]:
        wrapper = name.split(".")[-1].replace("'", "_prime")
        failure = f"cannot prove ensures contract for `arithmetic_{wrapper}`"
        goal = f"    {left},\n    {right})"
        controls = [NegativeControl(goal, f"    {false_left},\n    {false_right})",
                                    (failure, "no available equality proves the stated Identity"))]
        if premise:
            controls.append(NegativeControl(f"requires {premise}\n", "",
                                            (failure, "a cited law's premise is not established")))
        yield Port(prefix + name + "._proof_1_1", "MathlibNatDistancePrivate", f"PrivateDistance.{wrapper}", controls,
                   source_name="distance_private.omg", source_directory="Nat.multiplication",
                   source_dependencies=("law.omg", "subtraction.omg", "add_cancel.omg", "distance.omg",
                                        "distance_bounds.omg", "distance_extrema.omg"),
                   mathlib_module="Mathlib.Data.Nat.Dist", axiom_dependencies=("propext", "Classical.choice", "Quot.sound"),
                   replay=False)


def natural_distance_scale_ports():
    classical = ("propext", "Classical.choice", "Quot.sound")
    zero = "|nat|::Nat::Zero"
    one = f"|nat|::Nat::Succ {{ prev: {zero} }}"
    def port(name, machine, wrapper, source, changes, axioms, extra_controls=()):
        diagnostic = (f"cannot prove ensures contract for `{machine}`", "no available equality proves the stated Identity")
        return Port(f"Nat.{name}", "MathlibNatDistanceScale", f"MathlibNatDistanceScale.{wrapper}",
                    [NegativeControl(old, new, diagnostic) for old, new in changes] + list(extra_controls),
                    source_name=source,
                    source_directory="Nat.multiplication", source_dependencies=("law.omg", "subtraction.omg", "distance.omg"),
                    mathlib_module="Mathlib.Data.Nat.Dist", axiom_dependencies=axioms, replay=False)

    source = "distance_scale.omg"
    sub_nm, sub_mn = "|difference|::sub(n, m)", "|difference|::sub(m, n)"
    formula = f"|metric|::dist(n, m), |nat|::add({sub_nm}, {sub_mn})"
    yield port("dist.eq_1", "dist_eq_1", "distEquation", source, [
        (formula, f"|metric|::dist(n, m), {sub_nm}"), (formula, f"|metric|::dist(n, m), {sub_mn}"),
    ], ())

    for name, wrapper, left, right, result, citation in [
        ("dist_mul_right", "distMulRight", "n, k", "m, k", "|nat|::mul(|metric|::dist(n, m), k)",
         f"|nat|::add_mul({sub_nm}, {sub_mn}, k);"),
        ("dist_mul_left", "distMulLeft", "k, n", "k, m", "|nat|::mul(k, |metric|::dist(n, m))",
         "dist_mul_right(n, k, m);"),
    ]:
        args = f"|nat|::mul({left}), |nat|::mul({right})"
        original = f"|metric|::dist({args}), {result}"
        yield port(name, name, wrapper, source, [
            (original, f"|metric|::dist(n, |nat|::mul({right})), {result}"),
            (original, f"|metric|::dist(|nat|::mul({left}), m), {result}"),
            (original, f"|metric|::dist({args}), |metric|::dist(n, m)"), (citation, ""),
        ], classical)

    source = "distance_extrema.omg"
    sub = "|difference|::sub(maximum(i, j), minimum(i, j))"
    yield port("dist_eq_max_sub_min", "dist_eq_max_sub_min", "distEqMaxSubMin", source, [
        (sub, "|difference|::sub(minimum(i, j), maximum(i, j))"), (sub, "maximum(i, j)"),
        ("dist_eq_max_sub_min(a, b);", ""),
    ], ("propext",))

    premise = f"requires |proof|::Identity::<|nat|::Nat>(equal_mark(i, j), {zero})"
    two = f"|nat|::Nat::Succ {{ prev: {one} }}"
    adjacent_bound = f"|difference|::sub({one},\n    |metric|::dist({one}, {zero}))"
    stronger_bound = NegativeControl(adjacent_bound, adjacent_bound.replace(f"sub({one},", f"sub({two},"),
                                     ("cannot prove ensures contract for `adjacent_positive`",
                                      "no available equality proves the stated Identity"))
    yield port("dist_pos_of_ne", "dist_pos_of_ne", "distPosOfNe", source, [
        (premise, ""), (premise, "requires |proof|::Identity::<|nat|::Nat>(i, j)"),
        ("zero_distance_mark(i, j);", ""),
    ], classical, [stronger_bound])


def natural_distance_bound_ports():
    zero = "|nat|::Nat::Zero"
    dist = "|metric|::dist(n, m)"
    def bound(x, y):
        return f"ensures |proof|::Identity::<|nat|::Nat>(|difference|::sub({x}, {y}), {zero})"
    def port(name, wrapper, controls):
        return Port(f"Nat.{name}", "MathlibNatDistanceBounds", f"MathlibNatDistanceBounds.{wrapper}", controls,
                    source_name="distance_bounds.omg", source_directory="Nat.multiplication",
                    source_dependencies=("law.omg", "subtraction.omg", "distance.omg", "add_cancel.omg"),
                    mathlib_module="Mathlib.Data.Nat.Dist", axiom_dependencies=("propext", "Classical.choice", "Quot.sound"),
                    replay=False)
    def refusal(name, old, new="", reason="no available equality proves the stated Identity"):
        machine = name.replace("'", "_prime").split(".")[-1]
        return NegativeControl(old, new, (f"cannot prove ensures contract for `{machine}`", reason))

    for name, wrapper, value, endpoint, total, call in [
        ("dist_tri_right", "distTriRight", "m", "n", f"|nat|::add(n, {dist})", "dist_tri_right(a, b);"),
        ("dist_tri_right'", "distTriRightPrime", "n", "m", f"|nat|::add(m, {dist})", "dist_tri_right(m, n);"),
        ("dist_tri_left", "distTriLeft", "m", "n", f"|nat|::add({dist}, n)", "dist_tri_right(n, m);"),
        ("dist_tri_left'", "distTriLeftPrime", "n", "m", f"|nat|::add({dist}, m)", "dist_tri_right_prime(n, m);"),
    ]:
        original = bound(value, total)
        yield port(name, wrapper, [refusal(name, original, bound(value, endpoint)),
                                   refusal(name, original, bound(value, dist)), refusal(name, call)])

    name = "eq_of_dist_eq_zero"
    premise = f"requires |proof|::Identity::<|nat|::Nat>({dist}, {zero})\n"
    yield port(name, "eqOfDistEqZero", [
        refusal(name, "ensures |proof|::Identity::<|nat|::Nat>(n, m)",
                "ensures |proof|::Identity::<|nat|::Nat>(n, |nat|::Nat::Succ { prev: m })"),
        refusal(name, premise, reason="a cited law's premise is not established"),
        refusal(name, "    balance(n, m);\n", reason="a cited law's premise is not established"),
    ])

    name = "dist.triangle_inequality"
    outer, second = "|metric|::dist(n, k)", "|metric|::dist(m, k)"
    original = bound(outer, f"|nat|::add({dist}, {second})")
    yield port(name, "triangleInequality", [
        refusal(name, original, bound(outer, dist)), refusal(name, original, bound(outer, second)),
        refusal(name, "triangle_inequality(a, b, c);"),
        refusal(name, "dist_le_add(|nat|::Nat::Succ { prev: a }, k);"),
    ])


def natural_distance_ports():
    zero = "|nat|::Nat::Zero"
    nm = "|difference|::sub(n, m)"
    mn = "|difference|::sub(m, n)"
    proof = "|proof|::Identity::<|nat|::Nat>"
    classical = ("propext", "Classical.choice", "Quot.sound")
    for name, wrapper, lhs, rhs, premise, citations, axioms in [
        ("dist_comm", "distComm", "dist(n, m)", "dist(m, n)", None,
         [f"|nat|::add_comm({nm}, {mn});"], ("propext",)),
        ("dist_self", "distSelf", "dist(n, n)", zero, None,
         ["|difference|::sub_self(n);"], ("propext",)),
        ("dist_eq_zero", "distEqZero", "dist(n, m)", zero, "n, m", ["dist_self(n);"], classical),
        ("dist_eq_sub_of_le", "distEqSubOfLe", "dist(n, m)", mn, f"{nm}, {zero}",
         [f"|nat|::zero_add({mn});"], classical),
        ("dist_eq_sub_of_le_right", "distEqSubOfLeRight", "dist(n, m)", nm, f"{mn}, {zero}", [], classical),
        ("dist_zero_right", "distZeroRight", f"dist(n, {zero})", "n", None, ["|difference|::zero_sub(n);"], classical),
        ("dist_zero_left", "distZeroLeft", f"dist({zero}, n)", "n", None,
         [f"dist_comm({zero}, n);", "dist_zero_right(n);"], classical),
        ("dist_add_add_right", "distAddAddRight", "dist(|nat|::add(n, k), |nat|::add(m, k))", "dist(n, m)", None,
         ["sub_add_right(n, m, k);", "sub_add_right(m, n, k);"], classical),
        ("dist_add_add_left", "distAddAddLeft", "dist(|nat|::add(k, n), |nat|::add(k, m))", "dist(n, m)", None,
         ["|nat|::add_comm(k, n);", "|nat|::add_comm(k, m);", "dist_add_add_right(n, k, m);"], classical),
        ("dist_eq_intro", "distEqIntro", "dist(n, k)", "dist(l, m)", "|nat|::add(n, m), |nat|::add(k, l)",
         ["dist_add_add_right(n, m, k);", "dist_add_add_left(k, l, m);"], classical),
        ("dist_succ_succ", "distSuccSucc", "dist(|nat|::Nat::Succ { prev: i }, |nat|::Nat::Succ { prev: j })",
         "dist(i, j)", None, ["|difference|::succ_sub_succ(i, j);", "|difference|::succ_sub_succ(j, i);"], classical),
    ]:
        diagnostic = (f"cannot prove ensures contract for `{name}`", "no available equality proves the stated Identity")
        start = f"ensures {proof}({lhs}, "
        goal = start + rhs + ")"
        controls = [NegativeControl(goal, start + f"|nat|::Nat::Succ {{ prev: {rhs} }})", diagnostic)]
        if premise:
            controls.append(NegativeControl(f"requires {proof}({premise})\n", "", diagnostic))
        controls.extend(NegativeControl(f"    {call}\n", "", diagnostic) for call in citations)
        yield Port(f"Nat.{name}", "MathlibNatDistance", f"MathlibNatDistance.{wrapper}", controls,
                   source_name="distance.omg", source_directory="Nat.multiplication",
                   source_dependencies=("law.omg", "subtraction.omg"), mathlib_module="Mathlib.Data.Nat.Dist",
                   axiom_dependencies=axioms, replay=False)


def natural_subtraction_port(name, wrapper, left, right, citation=None, axioms=()):
    machine = name.replace("'", "_prime")
    diagnostic = (f"cannot prove ensures contract for `{machine}`",)
    left = left.replace("Nat::", "|nat|::Nat::")
    right = right.replace("Nat::", "|nat|::Nat::")
    equality = f"ensures |proof|::Identity::<|nat|::Nat>({left}, "
    successor = f"|nat|::Nat::Succ {{ prev: {right} }}"
    controls = [NegativeControl(equality + right + ")", equality + successor + ")", diagnostic)]
    if citation:
        controls.append(NegativeControl(citation, "", diagnostic))
    return Port(f"Nat.{name}", "NatSubtraction", wrapper, controls, source_name="subtraction.omg",
                source_directory="Nat.multiplication", source_dependencies=("law.omg",),
                axiom_dependencies=axioms, replay=False)


INTEGER_WIDTHS = (8, 16, 32, 64)


def fixed_width_comparison_ports():
    # Each row gives the whole comparison contract and a false conclusion.
    shapes = (
        ("le_refl", "x", (), "x <= x", "x < x"),
        ("le_rfl", "x", (), "x <= x", "x < x"),
        ("lt_irrefl", "x", (), "!(x < x)", "x < x"),
        ("le_of_eq", "xy", ("x == y",), "x <= y", "x < y"),
        ("le_of_lt", "xy", ("x < y",), "x <= y", "y <= x"),
        ("ne_of_lt", "xy", ("x < y",), "x != y", "x == y"),
        ("lt_asymm", "xy", ("x < y",), "!(y < x)", "y < x"),
        ("le_antisymm", "xy", ("x <= y", "y <= x"), "x == y", "x != y"),
        ("lt_of_le_of_lt", "xyz", ("x <= y", "y < z"), "x < z", "z < x"),
        ("lt_of_lt_of_le", "xyz", ("x < y", "y <= z"), "x < z", "z < x"),
        ("lt_of_le_of_ne", "xy", ("x <= y", "x != y"), "x < y", "y < x"),
        ("le_total", "xy", (), "x <= y || y <= x", "x < y || y < x"),
        ("lt_or_lt_of_ne", "xy", ("x != y",), "x < y || y < x", "x < y || x == y"),
        ("lt_or_le", "xy", (), "x < y || y <= x", "x < y || y < x"),
        ("le_or_lt", "xy", (), "x <= y || y < x", "x < y || y < x"),
        ("lt_or_eq_of_le", "xy", ("x <= y",), "x < y || x == y", "x < y || y < x"),
    )
    def lean_relation(clause):
        if clause.startswith("!(") and clause.endswith(")"):
            return "¬" + lean_relation(clause[2:-1])
        for omega, lean in ((" <= ", " ≤ "), (" == ", " = "), (" != ", " ≠ "), (" || ", " ∨ ")):
            clause = clause.replace(omega, lean)
        return clause

    for prefix, primitive in (("UInt", "u"), ("Int", "i")):
        for width in INTEGER_WIDTHS:
            scalar = f"{primitive}{width}"
            carrier = f"{prefix}{width}"
            constant = f"{carrier}.zero_lt_one"
            constant_header = "public machine zero_lt_one()\nensures "
            yield Port(constant, "FixedWidthOrder", constant, [
                NegativeControl(constant_header + f"0{scalar} < 1{scalar}", constant_header + f"1{scalar} < 0{scalar}",
                                ("cannot prove ensures contract for exit from zero_lt_one",)),
            ], source_directory="FixedWidth.order", source_name=f"{scalar}.omg",
                axiom_dependencies=("propext",), lean_type="0 < 1", replay=False)
            for name, variables, premises, goal, false_goal in shapes:
                parameters = ", ".join(f"{var}: {scalar}" for var in variables)
                def header(requirements, ensures):
                    return "\n".join([f"public machine {name}({parameters})",
                                      *(f"requires {req}" for req in requirements), f"ensures {ensures}\n{{"])
                original = header(premises, goal)
                failure = (f"cannot prove ensures contract for exit from {name} at statement",)
                controls = [NegativeControl(original, header(premises, false_goal), failure)]
                for i in range(len(premises)):
                    controls.append(NegativeControl(original, header(premises[:i] + premises[i + 1:], goal), failure))
                if name in ("lt_of_le_of_lt", "lt_of_lt_of_le", "ne_of_lt"):
                    weak = [premise.replace(" < ", " <= ") for premise in premises]
                    controls.append(NegativeControl(original, header(weak, goal), failure))
                if name == "le_total":
                    split = original + "\n    transition { x <= y -> {}, _ -> {} }"
                    controls.append(NegativeControl(split, original, failure))
                axioms = ("propext",)
                if prefix == "UInt" and name == "le_antisymm":
                    axioms = ()
                elif name in ("lt_or_le", "le_or_lt") or (
                    prefix == "Int" and name in ("ne_of_lt", "le_antisymm", "lt_of_le_of_ne", "lt_or_lt_of_ne")
                ):
                    axioms = ("propext", "Quot.sound")
                elif prefix == "Int" and name == "lt_or_eq_of_le":
                    axioms = ("propext", "Classical.choice", "Quot.sound")
                declaration = f"{carrier}.{name}"
                binders = " ".join(variables) + f" : {carrier}"
                binders = f"({binders})" if name in ("le_refl", "le_total", "lt_or_le", "le_or_lt") else f"{{{binders}}}"
                lean_type = f"∀ {binders}, " + " → ".join(lean_relation(clause) for clause in (*premises, goal))
                yield Port(declaration, "FixedWidthOrder", declaration, controls, source_directory="FixedWidth.order",
                           source_name=f"{scalar}.omg", axiom_dependencies=axioms, lean_type=lean_type, replay=False)


def fixed_width_order_equivalences():
    # Each false conclusion tests an endpoint or direction of the equivalence.
    shapes = (
        ("not_le", "(!(x <= y)) == (y < x)",
         "(!(x <= y)) == (y <= x)", "(!(x <= y)) == (x < y)", "¬x ≤ y ↔ y < x"),
        ("not_lt", "(!(x < y)) == (y <= x)",
         "(!(x < y)) == (y < x)", "(!(x < y)) == (x <= y)", "¬x < y ↔ y ≤ x"),
        ("lt_iff_le_and_ne", "(x < y) == (x <= y && x != y)",
         "(x <= y) == (x <= y && x != y)", "(x < y) == (x <= y && x == y)",
         "x < y ↔ x ≤ y ∧ x ≠ y"),
        ("le_iff_lt_or_eq", "(x <= y) == (x < y || x == y)",
         "(x < y) == (x < y || x == y)", "(x <= y) == (y < x || x == y)",
         "x ≤ y ↔ x < y ∨ x = y"),
        ("le_antisymm_iff", "(x == y) == (x <= y && y <= x)",
         "(x != y) == (x <= y && y <= x)", "(x == y) == (x <= y && x <= y)",
         "x = y ↔ x ≤ y ∧ y ≤ x"),
    )
    for prefix, primitive in (("UInt", "u"), ("Int", "i")):
        for width in INTEGER_WIDTHS:
            carrier, scalar = f"{prefix}{width}", f"{primitive}{width}"
            for name, goal, false_left, false_right, statement in shapes:
                declaration = f"{carrier}.{name}"
                header = f"public machine {name}(x: {scalar}, y: {scalar})\nensures "
                diagnostic = (f"cannot prove ensures contract for exit from {name}",)
                controls = [NegativeControl(header + goal, header + wrong, diagnostic)
                            for wrong in (false_left, false_right)]
                if name == "not_le":
                    axioms = ("propext",)
                elif prefix == "UInt":
                    axioms = () if name == "le_antisymm_iff" else ("propext",)
                elif name in ("le_iff_lt_or_eq", "not_lt"):
                    axioms = ("propext", "Classical.choice", "Quot.sound")
                else:
                    axioms = ("propext", "Quot.sound")
                yield Port(declaration, "FixedWidthOrder", declaration, controls,
                           source_directory="FixedWidth.order", source_name=f"{scalar}.omg",
                           axiom_dependencies=axioms, lean_type=f"∀ {{x y : {carrier}}}, {statement}",
                           replay=False)


def fixed_width_min_max_ports():
    for width in INTEGER_WIDTHS:
        for carrier, scalar in ((f"Int{width}", f"i{width}"), (f"UInt{width}", f"u{width}")):
            for operation, left, right in (("min", "a", "b"), ("max", "b", "a")):
                name = f"{operation}_def"
                header = f"public machine {name}(a: {scalar}, b: {scalar}) -> {scalar}\n"
                def contract(on_le, otherwise):
                    return header + f"ensures (!(a <= b) || result == {on_le}), ((a <= b) || result == {otherwise})"
                refusal = (f"cannot prove ensures contract for exit from {name}",)
                controls = [NegativeControl(contract(left, right), wrong, refusal)
                            for wrong in (contract(right, right), contract(left, left))]
                declaration = f"{carrier}.{name}"
                yield Port(declaration, "FixedWidthMinMax", declaration, controls,
                           source_directory="FixedWidth.min_max", source_name=f"{scalar}.omg",
                           lean_type=f"∀ {{a b : {carrier}}}, {operation} a b = if a ≤ b then {left} else {right}",
                           replay=False, run_source=operation == "min" and scalar in ("i8", "u64"))


def fixed_width_mask_order_ports():
    for width in INTEGER_WIDTHS:
        carrier, scalar = f"UInt{width}", f"u{width}"
        both = f"x0: {scalar}, x1: {scalar}"
        for name, parameters, lean_statement, requirement, goal, false_goal in (
            ("and_le_left", both, f"∀ (x y : {carrier}), x &&& y ≤ x",
             "", "((x0 & x1) <= x0)", "((x0 & x1) < x0)"),
            ("and_le_right", both, f"∀ (x y : {carrier}), x &&& y ≤ y",
             "", "((x0 & x1) <= x1)", "((x0 & x1) < x1)"),
            ("left_le_or", both, f"∀ (x y : {carrier}), x ≤ x ||| y",
             "", "(x0 <= (x0 | x1))", "(x0 < (x0 | x1))"),
            ("right_le_or", both, f"∀ (x y : {carrier}), y ≤ x ||| y",
             "", "(x1 <= (x0 | x1))", "(x1 < (x0 | x1))"),
            ("lt_add_one", f"x0: {scalar}", f"∀ (x : {carrier}), x ≠ -1 → x < x + 1",
             f"requires (x0 != (0{scalar} -% 1{scalar}))\n",
             f"(x0 < (x0 +% 1{scalar}))", f"((x0 +% 1{scalar}) < x0)"),
            ("and_lt_add_one", both, f"∀ (x y : {carrier}), y ≠ -1 → x &&& y < y + 1",
             f"requires (x1 != (0{scalar} -% 1{scalar}))\n",
             f"((x0 & x1) < (x1 +% 1{scalar}))", "((x0 & x1) < x1)"),
        ):
            header = f"public machine {name}({parameters})\n"
            original = header + requirement + "ensures " + goal
            controls = [NegativeControl(original, header + requirement + "ensures " + false_goal,
                                        (f"cannot prove ensures contract for exit from {name}",))]
            if requirement:
                helper = "below_max" if name == "lt_add_one" else "lt_add_one"
                controls.append(NegativeControl(original, header + "ensures " + goal,
                                                (f"cannot prove requires contract for call {helper} from {name}",)))
            declaration = f"{carrier}.{name}"
            replay = width in (8, 64) and name in ("and_le_left", "left_le_or")
            yield Port(declaration, "FixedWidthMaskOrder", declaration, controls,
                       source_directory="FixedWidth.mask_order", source_name=f"{scalar}.omg",
                       axiom_dependencies=("propext", "Quot.sound"), lean_type=lean_statement, replay=replay,
                       saved_caller=f"{scalar}_{name}_caller.omg" if replay else "main.omg")


def fixed_width_ring_ports():
    # The signed and unsigned declarations can use different axioms for the same law.
    common = (
        (("propext",), "add_assoc add_comm add_mul add_sub_cancel add_zero mul_add mul_assoc "
         "mul_one mul_succ mul_two mul_zero one_mul sub_add_cancel sub_eq_add_neg sub_self "
         "sub_zero succ_mul two_mul zero_add zero_mul"),
        (("propext", "Quot.sound"), "add_neg_eq_sub mul_neg mul_sub neg_add neg_eq_neg_one_mul "
         "neg_mul neg_mul_comm neg_mul_neg neg_neg neg_sub sub_mul sub_neg"),
        (("propext", "Classical.choice", "Quot.sound"), "add_left_neg add_right_neg"),
        ((), "neg_zero"),
    )
    signed = (((), "mul_comm zero_sub"), (("propext", "Quot.sound"), "sub_sub"))
    unsigned = ((("propext",), "mul_comm zero_sub"), ((), "neg_one_eq"),
                (("propext", "Quot.sound"), "sub_eq_add_mul"))
    yield from fixed_width_equation_ports("FixedWidth.ring", common, signed, unsigned)


def fixed_width_bitwise_ports():
    quot = ("propext", "Quot.sound")
    choice = ("propext", "Classical.choice", "Quot.sound")
    common = (
        (quot, "and_assoc and_comm and_self and_zero not_neg_one not_zero or_assoc or_comm "
         "or_self or_zero xor_assoc xor_comm xor_self xor_zero zero_and zero_or zero_xor"),
        (choice, "and_neg_one and_not_self neg_add_mul_eq_mul_not neg_eq_not_add "
         "neg_mul_not_eq_add_mul neg_one_and neg_one_or neg_one_xor not_and_self "
         "not_eq_neg_sub not_not not_or_self not_xor or_neg_one or_not_self xor_neg_one xor_not"),
    )
    for port in fixed_width_equation_ports("FixedWidth.bitwise", common, ((choice, "not_eq_neg_add"),), ()):
        scalar = Path(port.source_name).stem
        if scalar in ("i8", "u16") and port.lean_theorem in ("and_comm", "or_comm", "xor_self"):
            port = replace(port, replay=True, saved_caller=f"{scalar}_{port.lean_theorem}_caller.omg")
        yield port
    yield from fixed_width_implication_ports("FixedWidth.bitwise", (
        (choice, "not_eq_comm not_inj"),
        (quot, "xor_eq_zero_iff xor_left_inj xor_right_inj"),
    ))


def fixed_width_bitwise_extrema_ports():
    for width in INTEGER_WIDTHS:
        for carrier, scalar in ((f"Int{width}", f"i{width}"), (f"UInt{width}", f"u{width}")):
            for theorem, form, axioms in (
                ("and_eq_neg_one_iff", "equivalence", ("propext", "Classical.choice", "Quot.sound")),
                ("or_eq_zero_iff", "equivalence", ("propext", "Quot.sound")),
                ("not_ne_self", "disequality", ("propext", "Classical.choice", "Quot.sound")),
                ("ne_not_self", "disequality", ("propext", "Classical.choice", "Quot.sound")),
                ("zero_ne_one", "disequality", ("propext",)),
            ):
                yield Port(f"{carrier}.{theorem}", "FixedWidthEquations", theorem, [], replay=False,
                           source_directory="FixedWidth.bitwise", source_name=f"{scalar}_extrema.omg",
                           source_dependencies=(f"{scalar}.omg",), axiom_dependencies=axioms,
                           compiled_integer_form=form)


def fixed_width_equation_ports(directory, common, signed, unsigned):
    for width in INTEGER_WIDTHS:
        for carrier, scalar, extra in ((f"Int{width}", f"i{width}", signed),
                                      (f"UInt{width}", f"u{width}", unsigned)):
            for axioms, names in (*common, *extra):
                for name in names.split():
                    yield Port(f"{carrier}.{name}", "FixedWidthEquations", name, [], replay=False,
                               source_directory=directory, source_name=f"{scalar}.omg",
                               axiom_dependencies=axioms, compiled_integer_form="equation")


def fixed_width_cancellation_ports():
    laws = (
        (("propext",), "add_eq_left add_eq_right add_left_inj add_right_inj eq_sub_iff_add_eq "
         "left_eq_add right_eq_add sub_eq_iff_eq_add sub_left_inj"),
        (("propext", "Quot.sound"), "neg_inj neg_ne_zero sub_right_inj"),
    )
    yield from fixed_width_implication_ports("FixedWidth.ring", laws)


def fixed_width_implication_ports(directory, laws):
    for width in INTEGER_WIDTHS:
        for carrier, scalar in ((f"Int{width}", f"i{width}"), (f"UInt{width}", f"u{width}")):
            for axioms, names in laws:
                for name in names.split():
                    yield Port(f"{carrier}.{name}", "FixedWidthEquations", name, [], replay=False,
                               source_directory=directory, source_name=f"{scalar}_cancellation.omg",
                               source_dependencies=(f"{scalar}.omg",), axiom_dependencies=axioms,
                               compiled_integer_form="equivalence")


def check_integer_statement(port, report, source):
    row = compiled_statement(port, report)
    scalar = row["scalar"]
    if row["form"] != port.compiled_integer_form:
        raise RuntimeError(f"Lean statement has unexpected form for {port.name}")
    if port.compiled_integer_form == "equivalence":
        return check_cancellation_directions(port, row, source)
    if port.compiled_integer_form == "disequality":
        parameters = ", ".join(f"x{i}: {scalar}" for i in range(row["arity"]))
        prefix = f"public machine {port.lean_theorem}({parameters})\nensures "
        header = prefix + row["left"]
        if source.count(header + "\n{") != 1:
            raise RuntimeError(f"Omega disequality differs from Lean for {port.name}")
        return [NegativeControl(header, prefix + "!" + row["left"],
                                (f"cannot prove ensures contract for exit from {port.lean_theorem}",))]
    if port.source_name != f"{scalar}.omg":
        raise RuntimeError(f"Omega carrier differs from Lean for {port.name}")
    parameters = ", ".join(f"x{i}: {scalar}" for i in range(row["arity"]))
    prefix = f"public machine {port.lean_theorem}({parameters})\nensures {row['left']} == "
    header = prefix + row["right"]
    if source.count(header + "\n{}") != 1:
        raise RuntimeError(f"Omega modular equation differs from Lean for {port.name}")
    return [NegativeControl(header, prefix + f"({row['right']} +% 1{scalar})",
                            (f"cannot prove ensures contract for exit from {port.lean_theorem} at statement",))]


def check_cancellation_directions(port, row, source):
    scalar = row["scalar"]
    parameters = ", ".join(f"x{i}: {scalar}" for i in range(row["arity"]))
    left, right = row["left"], row["right"]
    reverse = ("backward", right, left)
    if port.lean_theorem == "neg_ne_zero":
        # Lean checks the contrapositive bridge for these decidable equalities.
        if left.count(" != ") != 1 or right.count(" != ") != 1:
            raise RuntimeError(f"Expected two disequalities for {port.name}")
        reverse = ("backward_contrapositive", left.replace(" != ", " == "), right.replace(" != ", " == "))
    controls = []
    for direction, premise, conclusion in (("forward", left, right), reverse):
        name = f"{port.lean_theorem}_{direction}"
        prefix = f"public machine {name}({parameters})\nrequires {premise}\nensures "
        header = prefix + conclusion
        if source.count(header + "\n{") != 1:
            raise RuntimeError(f"Omega {direction} implication differs from Lean for {port.name}")
        controls.append(NegativeControl(header, prefix + f"!{conclusion}",
                                        (f"cannot prove ensures contract for exit from {name} at statement",)))
    return controls


def fixed_width_bound_ports():
    # The Lean file checks each signed minimum and maximum against its decimal literal.
    for width in INTEGER_WIDTHS:
        low = -(1 << (width - 1))
        high = (1 << (width - 1)) - 1
        carrier = f"Int{width}"
        minimum, maximum = f"{carrier}.minValue", f"{carrier}.maxValue"
        signed = (
            ("minValue_le", f"{minimum} ≤ a", f"{low} <= a", (f"{low} < a",)),
            ("le_maxValue", f"a ≤ {maximum}", f"a <= {high}", (f"a < {high}",)),
            ("not_lt_minValue", f"¬a < {minimum}", f"!(a < {low})", (f"!(a <= {low})",)),
            ("not_maxValue_lt", f"¬{maximum} < a", f"!({high} < a)", (f"!({high} <= a)",)),
            ("le_minValue_iff", f"a ≤ {minimum} ↔ a = {minimum}",
             f"(a <= {low}) == (a == {low})",
             (f"(a < {low}) == (a == {low})", f"(a <= {low}) == (a != {low})")),
            ("maxValue_le_iff", f"{maximum} ≤ a ↔ a = {maximum}",
             f"({high} <= a) == (a == {high})",
             (f"({high} < a) == (a == {high})", f"({high} <= a) == (a != {high})")),
        )
        unsigned = (
            ("zero_le", "0 ≤ a", "0 <= a", ("0 < a",)),
            ("not_lt_zero", "¬a < 0", "!(a < 0)", ("!(a <= 0)",)),
            ("lt_one_iff", "a < 1 ↔ a = 0", "(a < 1) == (a == 0)",
             ("(a <= 1) == (a == 0)", "(a < 1) == (a != 0)")),
            ("le_zero_iff", "a ≤ 0 ↔ a = 0", "(a <= 0) == (a == 0)",
             ("(a < 0) == (a == 0)", "(a <= 0) == (a != 0)")),
            ("pos_iff_ne_zero", "0 < a ↔ a ≠ 0", "(0 < a) == (a != 0)",
             ("(0 <= a) == (a != 0)", "(0 < a) == (a == 0)")),
        )
        for owner, scalar, laws in ((carrier, f"i{width}", signed), (f"UInt{width}", f"u{width}", unsigned)):
            for name, proposition, conclusion, false_conclusions in laws:
                binder = f"(a : {owner})" if name in ("le_maxValue", "minValue_le") else f"{{a : {owner}}}"
                header = f"public machine {name}(a: {scalar})\nensures "
                diagnostic = (f"cannot prove ensures contract for exit from {name}",)
                controls = [NegativeControl(header + conclusion, header + wrong, diagnostic)
                            for wrong in false_conclusions]
                axioms = ("propext", "Classical.choice", "Quot.sound") if owner == carrier else ("propext",)
                if name == "lt_one_iff":
                    axioms = ("propext", "Quot.sound")
                declaration = f"{owner}.{name}"
                yield Port(declaration, "FixedWidthBounds", declaration, controls, source_name=f"{scalar}.omg",
                           source_directory="FixedWidth.bounds", lean_type=f"∀ {binder}, {proposition}",
                           axiom_dependencies=axioms, replay=False)


def integer_order_ports(theorem, relation, suffix):
    conclusion = f"ensures x {relation} z"
    reversed_goal = f"ensures z {relation} x"
    left, right = f"requires x {relation} y", f"requires y {relation} z"
    failure = f"cannot prove ensures contract for exit from {theorem}"
    unchanged_goal = (failure, f"x {relation} z.")
    controls = [
        NegativeControl(conclusion, reversed_goal, (failure, f"z {relation} x.")),
        NegativeControl(left, "", unchanged_goal),
        NegativeControl(right, "", unchanged_goal),
    ]
    if theorem == "le_trans":
        controls.insert(0, NegativeControl(conclusion, "ensures x < z", (failure, "x < z.")))
    else:
        controls.append(NegativeControl(left + "\n" + right,
                                        "requires x <= y\nrequires y <= z", unchanged_goal))
    for prefix in ("UInt", "Int"):
        for width in INTEGER_WIDTHS:
            carrier = f"{prefix}{width}"
            wrapper = "FixedWidth" + suffix
            if carrier == "UInt64" and theorem == "le_trans":
                wrapper = "UInt64LeTrans"
            yield Port(f"{carrier}.{theorem}", wrapper, f"{carrier.lower()}{suffix}",
                       controls, axiom_dependencies=("propext",))


PORTS = (
    *boolean_ports(),
    Port(
        "Eq.symm", "EqSymm", "eqSymm",
        [
            NegativeControl("requires |proof|::Identity::<T>($x, $y)", "", (
                "cannot prove ensures contract for exit from eq_symm",
                "no available equality proves the stated Identity",
            )),
            NegativeControl("ensures |proof|::Identity::<T>($y, $x)", "ensures !|proof|::Identity::<T>($y, $x)", (
                "!|proof|::Identity::<T>($y, $x).", "the goal is false",
            )),
        ],
        source_name="generic.omg",
        replay=False,
    ),
    Port(
        "Eq.symm.Bool", "EqSymm", "eqSymmBool",
        [
            NegativeControl("ensures y == x", "ensures y != x", (
                "cannot prove ensures contract for exit from eq_symm", "y != x",
            )),
            NegativeControl("requires x == y", "", (
                "cannot prove ensures contract for exit from eq_symm", "y == x",
            )),
        ],
    ),
    *option_consumer_ports(),
    *option_fallback_ports(),
    *mathlib_option_eliminator_ports(),
    *sum_ports(),
    *sum_getter_ports(),
    *sum_map_observation_ports(),
    *sum_eliminator_ports(),
    *sum_observer_ports(),
    *mathlib_product_map_ports(),
    *product_ports(),
    *product_function_equalities(),
    *product_projection_ports(),
    Port("Std.IsPreorder.le_refl", "StdPreorder", "StdPreorder.reflexivity", [
        NegativeControl("a: A\n): r(a, a) = order", "a: A, b: A\n): r(a, b) = order",
                        ("`project_refl` is not well formed", "TypeMismatch")),
        NegativeControl("): r(a, a) = reflexive(a);", "): r(a, a) = a;",
                        ("`use_refl` is not well formed", "TypeMismatch")),
    ], source_directory="Std.IsPreorder", source_name="le_refl.omg",
         source_dependencies=("operations.omg",), replay=False),
    Port("Std.IsPreorder.le_trans", "StdPreorder", "StdPreorder.transitivity", [
        NegativeControl("): r(a, c) = order", "): r(c, a) = order",
                        ("`project_trans` is not well formed", "TypeMismatch")),
        NegativeControl("transitive(a, b, c, ab, bc);", "transitive(a, b, c, ab, ab);",
                        ("`use_trans` is not well formed", "ArgumentTypeMismatch")),
        NegativeControl("bc: r(b, c)\n): r(a, c) = order", "bc: r(c, b)\n): r(a, c) = order",
                        ("`project_trans` is not well formed", "ArgumentTypeMismatch")),
    ], source_directory="Std.IsPreorder", source_name="le_trans.omg",
         source_dependencies=("operations.omg",), replay=False),
    Port(
        "Option.map_none", "OptionMap", "optionMapNone",
        [NegativeControl(
            "(f: A -> B) -> |proof|::Identity::<|opt|::Option<B>>(\n"
            "        |opt|::map::<A, B>(f, |opt|::none::<A>()), |opt|::none::<B>());",
            "(x: |opt|::Option<A>) -> (f: A -> B) -> |proof|::Identity::<|opt|::Option<B>>(\n"
            "        |opt|::map::<A, B>(f, x), |opt|::none::<B>());",
            ("cannot prove ensures contract for `map_none`", "no available equality proves the stated Identity"),
        )],
        source_directory="Option.map_equations", source_name="map_none.omg",
        source_dependencies=("definitions.omg",), replay=False,
    ),
    Port(
        "Option.map_some", "OptionMap", "optionMapSome",
        [NegativeControl(
            "|opt|::some::<B>(f(a)));", "|opt|::none::<B>());",
            ("cannot prove ensures contract for `map_some`", "no available equality proves the stated Identity"),
        )],
        source_directory="Option.map_equations", source_name="map_some.omg",
        source_dependencies=("definitions.omg",), replay=False,
    ),
    Port(
        "Option.map_id_apply", "OptionMap", "optionMapIdApply",
        [
            NegativeControl(
                "identity::<A>(), x), x);", "identity::<A>(), x), |opt|::none::<A>());",
                ("cannot prove ensures contract for `map_id_apply` in the case `Some`",
                 "no available equality proves the stated Identity"),
            ),
            NegativeControl(
                "        |opt|::Option::None -> {},\n", "",
                ("match over `Option` does not cover `Option::None`",),
            ),
            NegativeControl(
                "        |opt|::Option::Some { value } -> {}\n", "",
                ("match over `Option` does not cover `Option::Some`",),
            ),
        ],
        source_directory="Option.map_equations", source_name="map_id_apply.omg",
        source_dependencies=("definitions.omg",), axiom_dependencies=("propext", "Quot.sound"),
        replay=False,
    ),
    Port(
        "Option.map_map", "OptionMap", "optionMapMap",
        [
            NegativeControl(
                "map::<A, C>(compose::<A, B, C>(g, f), x));", "Option::None);",
                ("cannot prove ensures contract for `map_map` in the case `Some`",
                 "no available equality proves the stated Identity"),
            ),
            NegativeControl(
                "        Option::None -> {},\n", "",
                ("match over `Option` does not cover `Option::None`",),
            ),
            NegativeControl(
                "        Option::Some { value } -> {}\n", "",
                ("match over `Option` does not cover `Option::Some`",),
            ),
        ],
        axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.append_nil", "ListAppendNil", "listAppendNilType",
        [
            NegativeControl("append::<T>(xs, List::Nil), xs", "append::<T>(xs, xs), xs", (
                "cannot prove ensures contract for `append_nil` in the case", "::Cons`", "no available equality",
            )),
            NegativeControl("append_nil::<T>(tail);", "", (
                "cannot prove ensures contract for `append_nil` in the case", "::Cons`", "no available equality",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.append_assoc", "ListAppendAssoc", "listAppendAssocType",
        [
            NegativeControl(
                "append::<T>(xs, append::<T>(ys, zs))", "append::<T>(xs, append::<T>(zs, ys))",
                ("cannot prove ensures contract for `append_assoc` in the case", "::Nil`"),
            ),
            NegativeControl("append_assoc::<T>(tail, ys, zs);", "", (
                "cannot prove ensures contract for `append_assoc` in the case", "::Cons`",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "mul_assoc", "MathlibSemigroup", "mathlibMulAssoc",
        [
            NegativeControl("S::mul(a, S::mul(b, c))", "S::mul(a, S::mul(a, c))", (
                "cannot prove ensures contract for exit from mul_assoc", "no available equality",
            )),
            NegativeControl("mul(a, mul(b, c)));", "mul(mul(a, b), c));", (
                "cannot prove ensures contract for exit from mul_assoc", "no available equality",
            )),
        ],
        source_directory="Mathlib.mul_assoc", mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
    ),
    Port(
        "mul_left_comm", "MathlibSemigroup", "mathlibMulLeftComm",
        [
            NegativeControl("Ops::mul($b, Ops::mul($a, $c))", "Ops::mul($b, Ops::mul($b, $c))", (
                "cannot prove ensures contract for exit from mul_left_comm", "no available equality",
            )),
            NegativeControl("Ops::mul_assoc(a, b, c);", "", (
                "cannot prove ensures contract for exit from mul_left_comm", "no available equality",
            )),
            NegativeControl("Ops::mul_comm(a, b);", "", (
                "cannot prove ensures contract for exit from mul_left_comm", "no available equality",
            )),
            NegativeControl("Ops::mul_assoc(b, a, c);", "", (
                "cannot prove ensures contract for exit from mul_left_comm", "no available equality",
            )),
        ],
        source_directory="Mathlib.mul_left_comm", mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
    ),
    Port(
        "mul_left_comm.Bool", "MathlibSemigroup", "andMulLeftComm",
        [
            NegativeControl("use and.omg as instance;", "use left_projection.omg as instance;", (
                "cannot prove ensures contract for exit from BoolProduct::mul_comm",
                "no available equality proves the stated Identity",
            )),
            NegativeControl("|instance|::BoolProduct::mul($a, $c)))",
                            "|instance|::BoolProduct::mul($b, $c)))", (
                "cannot prove ensures contract for exit from use_left_comm",
                "no available equality proves the stated Identity",
            )),
        ],
        source_directory="Mathlib.mul_left_comm", source_name="boolean.omg",
        source_dependencies=("law.omg", "and.omg", "left_projection.omg"),
        mathlib_module="Mathlib.Algebra.Group.Basic", replay=False, run_source=True,
    ),
    Port(
        "mul_right_comm", "MathlibSemigroup", "mulRightComm",
        [NegativeControl("Ops::mul(Ops::mul($a, $c), $b))", "Ops::mul(Ops::mul($a, $c), $a))", (
            "cannot prove ensures contract for exit from mul_right_comm at statement", "no available equality",
        ))],
        source_directory="Mathlib.mul_left_comm", source_name="permutations.omg", source_dependencies=("law.omg",),
        mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
    ),
    Port(
        "mul_rotate", "MathlibSemigroup", "mulRotate",
        [NegativeControl("Ops::mul(Ops::mul($b, $c), $a))", "Ops::mul(Ops::mul($b, $c), $c))", (
            "cannot prove ensures contract for exit from mul_rotate at statement", "no available equality",
        ))],
        source_directory="Mathlib.mul_left_comm", source_name="permutations.omg", source_dependencies=("law.omg",),
        mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
        axiom_dependencies=("propext",),
    ),
    Port(
        "mul_rotate'", "MathlibSemigroup", "mulRotateRight",
        [NegativeControl("Ops::mul($b, Ops::mul($c, $a)))", "Ops::mul($b, Ops::mul($c, $c)))", (
            "cannot prove ensures contract for exit from mul_rotate_right at statement", "no available equality",
        ))],
        source_directory="Mathlib.mul_left_comm", source_name="permutations.omg", source_dependencies=("law.omg",),
        mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
        axiom_dependencies=("propext",),
    ),
    Port(
        "mul_mul_mul_comm'", "MathlibSemigroup", "mulMulMulCommLeft",
        [NegativeControl("Ops::mul(Ops::mul(Ops::mul($a, $c), $b), $d))", "Ops::mul(Ops::mul(Ops::mul($a, $c), $b), $b))", (
            "cannot prove ensures contract for exit from mul_mul_mul_comm_left at statement", "no available equality",
        ))],
        source_directory="Mathlib.mul_left_comm", source_name="permutations.omg", source_dependencies=("law.omg",),
        mathlib_module="Mathlib.Algebra.Group.Basic", replay=False,
        axiom_dependencies=("propext", "Classical.choice", "Quot.sound"),
    ),
    list_interval_port("length", "intervalLength", [
        interval_control("length", "length(ico(n, m)), sub(m, n))", "length(ico(n, m)), m)"),
        interval_control("length", "    range_length(n, sub(m, n));\n", ""),
    ]),
    list_interval_port("self_empty", "intervalSelfEmpty", [
        interval_control("self_empty", "ico(n, n), NatList::Nil)", "ico(n, n), NatList::Cons { head: n, tail: NatList::Nil })"),
        interval_control("self_empty", "    sub_self(n);\n", ""),
    ]),
    list_interval_port("succ_singleton", "intervalSuccSingleton", [
        interval_control("succ_singleton", "ico(n, Nat::Succ { prev: n }), NatList::Cons { head: n,",
                         "ico(n, Nat::Succ { prev: n }), NatList::Cons { head: Nat::Succ { prev: n },"),
        interval_control("succ_singleton", "    sub_succ_self(n);\n", ""),
    ]),
    *interval_ports(),
    *padded_prefix_ports(),
    *list_slice_ports(),
    *list_flatten_ports(),
    *list_boolean_quantifier_ports(),
    *list_fold_duality_ports(),
    *list_map_ports(),
    *list_map_consumer_ports(),
    Port(
        "List.replicate_add", "MathlibListReplicateAdd", "mathlibListReplicateAddType",
        [
            NegativeControl(
                "append::<T>(replicate::<T>(m, value), replicate::<T>(n, value))",
                "append::<T>(replicate::<T>(m, value), replicate::<T>(m, value))",
                ("cannot prove ensures contract for `replicate_add` in the case", "::Zero`"),
            ),
            NegativeControl("zero_add(n);", "", (
                "cannot prove ensures contract for `replicate_add` in the case", "::Zero`",
            )),
            NegativeControl("succ_add(prev, n);", "", (
                "cannot prove ensures contract for `replicate_add` in the case", "::Succ`",
            )),
            NegativeControl("replicate_add::<T>(prev, n, value);", "", (
                "cannot prove ensures contract for `replicate_add` in the case", "::Succ`",
            )),
        ],
        axiom_dependencies=("propext",),
        source_directory="Mathlib.List.replicate_add",
        mathlib_module="Mathlib.Data.List.Basic",
        replay=False,
    ),
    Port(
        "List.length_append", "ListLengthAppend", "listLengthAppendType",
        [
            NegativeControl(
                "add(length::<T>(xs), length::<T>(ys)))",
                "Nat::Succ { prev: add(length::<T>(xs), length::<T>(ys)) })",
                ("cannot prove ensures contract for `length_append` in the case", "::Nil`"),
            ),
            NegativeControl("zero_add(length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case", "::Nil`",
            )),
            NegativeControl("length_append::<T>(tail, ys);", "", (
                "cannot prove ensures contract for `length_append` in the case", "::Cons`",
            )),
            NegativeControl("succ_add(length::<T>(tail), length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case", "::Cons`",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.length_append.Bool", "ListLengthAppend", "listLengthAppendBool",
        [
            NegativeControl(
                "add(length(xs), length(ys)))", "Nat::Succ { prev: add(length(xs), length(ys)) })",
                ("cannot prove ensures contract for `length_append` in the case `List::Nil`",),
            ),
            NegativeControl("zero_add(length(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case `List::Nil`",
            )),
            NegativeControl("length_append(tail, ys);", "", (
                "cannot prove ensures contract for `length_append` in the case `List::Cons`",
            )),
            NegativeControl("succ_add(length(tail), length(ys));", "", (
                "cannot prove ensures contract for `length_append` in the case `List::Cons`",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "Nat.zero_add", "NatAddLaws", "natZeroAdd",
        [
            NegativeControl(
                "add(Nat::Zero, b), b)", "add(Nat::Zero, b), Nat::Succ { prev: b })",
                ("cannot prove ensures contract for `zero_add`", "no available equality"),
            ),
            NegativeControl(
                "zero_add(prev);", "",
                ("cannot prove ensures contract for `zero_add`", "no available equality"),
            ),
        ],
        source_directory="Nat.multiplication",
        replay=False,
    ),
    Port(
        "Nat.succ_add", "NatAddLaws", "natSuccAdd",
        [
            NegativeControl(
                "add(Nat::Succ { prev: a }, b), Nat::Succ { prev: add(a, b) })", "add(Nat::Succ { prev: a }, b), add(a, b))",
                ("cannot prove ensures contract for `succ_add`", "no available equality"),
            ),
            NegativeControl(
                "succ_add(a, prev);", "",
                ("cannot prove ensures contract for `succ_add`", "no available equality"),
            ),
        ],
        source_directory="Nat.multiplication",
        replay=False,
    ),
    Port(
        "Nat.add_assoc", "NatAddLaws", "natAddAssoc",
        [
            NegativeControl(
                "add(add(a, b), c), add(a, add(b, c)))", "add(add(a, b), c), add(a, b))",
                ("cannot prove ensures contract for `add_assoc`", "no available equality"),
            ),
            NegativeControl(
                "add_assoc(a, b, prev);", "",
                ("cannot prove ensures contract for `add_assoc`", "no available equality"),
            ),
        ],
        source_directory="Nat.multiplication",
        replay=False,
    ),
    Port(
        "Nat.add_left_comm", "NatAddLaws", "natAddLeftComm",
        [
            NegativeControl(
                "add(a, add(b, c)), add(b, add(a, c)))", "add(a, add(b, c)), add(b, c))",
                ("cannot prove ensures contract for `add_left_comm`", "no available equality"),
            ),
            NegativeControl(
                "add_comm(a, b);", "",
                ("cannot prove ensures contract for `add_left_comm`", "no available equality"),
            ),
        ],
        source_directory="Nat.multiplication",
        replay=False,
    ),
    Port(
        "Nat.add_right_comm", "NatAddLaws", "natAddRightComm",
        [
            NegativeControl(
                "add(add(a, b), c), add(add(a, c), b))", "add(add(a, b), c), add(a, c))",
                ("cannot prove ensures contract for `add_right_comm`", "no available equality"),
            ),
            NegativeControl(
                "add_comm(b, c);", "",
                ("cannot prove ensures contract for `add_right_comm`", "no available equality"),
            ),
        ],
        source_directory="Nat.multiplication",
        replay=False,
    ),
    Port(
        "Nat.add_add_add_comm", "NatAddLaws", "natAddAddAddComm",
        [
            NegativeControl(
                "add(add(a, b), add(c, d)), add(add(a, c), add(b, d)))", "add(add(a, b), add(c, d)), add(add(a, c), d))",
                ("cannot prove ensures contract for `add_add_add_comm`", "no available equality"),
            ),
            NegativeControl(
                "add_left_comm(b, c, d);", "",
                ("cannot prove ensures contract for `add_add_add_comm`", "no available equality"),
            ),
        ],
        source_directory="Nat.multiplication",
        replay=False,
    ),
    Port(
        "Nat.mul_add", "NatMultiplication", "natMulAdd",
        [
            NegativeControl("add(mul(a, b), mul(a, c))", "add(mul(a, b), c)", (
                "cannot prove ensures contract for `mul_add` in the case `Nat::Succ`",
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Succ`",
            )),
            NegativeControl("mul_add(a, b, prev);", "", (
                "cannot prove ensures contract for `mul_add` in the case `Nat::Succ`",
            )),
            NegativeControl("add_assoc(mul(a, b), mul(a, prev), a);", "", (
                "cannot prove ensures contract for `mul_add` in the case `Nat::Succ`",
            )),
        ],
        source_directory="Nat.multiplication",
        replay=False,
    ),
    Port(
        "Nat.mul_assoc", "NatMultiplication", "natMulAssoc",
        [
            NegativeControl("mul(mul(a, b), c), mul(a, mul(b, c))", "mul(mul(a, b), c), mul(a, b)", (
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Zero`",
            )),
            NegativeControl("mul_assoc(a, b, prev);", "", (
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Succ`",
            )),
            NegativeControl("mul_add(a, mul(b, prev), b);", "", (
                "cannot prove ensures contract for `mul_assoc` in the case `Nat::Succ`",
            )),
        ],
        source_directory="Nat.multiplication",
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "Nat.mul_zero", "NatMultiplication", "natMulZero",
        [
            NegativeControl("mul(a, Nat::Zero), Nat::Zero", "mul(a, Nat::Zero), a", (
                "cannot prove ensures contract for `mul_zero`",
            )),
        ],
        source_directory="Nat.multiplication", replay=False,
    ),
    Port(
        "Nat.mul_succ", "NatMultiplication", "natMulSucc",
        [
            NegativeControl("add(mul(a, b), a))", "add(mul(a, b), b))", (
                "cannot prove ensures contract for `mul_succ`",
            )),
        ],
        source_directory="Nat.multiplication", replay=False,
    ),
    Port(
        "Nat.zero_mul", "NatMultiplication", "natZeroMul",
        [
            NegativeControl("mul(Nat::Zero, b), Nat::Zero", "mul(Nat::Zero, b), b", (
                "cannot prove ensures contract for `zero_mul` in the case `Nat::Succ`",
            )),
            NegativeControl("zero_mul(prev);", "", (
                "cannot prove ensures contract for `zero_mul` in the case `Nat::Succ`",
            )),
        ],
        source_directory="Nat.multiplication", replay=False,
    ),
    Port(
        "Nat.one_mul", "NatMultiplication", "natOneMul",
        [
            NegativeControl("mul(Nat::Succ { prev: Nat::Zero }, b), b", "mul(Nat::Succ { prev: Nat::Zero }, b), Nat::Zero", (
                "cannot prove ensures contract for `one_mul` in the case `Nat::Succ`",
            )),
            NegativeControl("one_mul(prev);", "", (
                "cannot prove ensures contract for `one_mul` in the case `Nat::Succ`",
            )),
        ],
        source_directory="Nat.multiplication", replay=False,
    ),
    Port(
        "Nat.mul_one", "NatMultiplication", "natMulOne",
        [
            NegativeControl("mul(a, Nat::Succ { prev: Nat::Zero }), a", "mul(a, Nat::Succ { prev: Nat::Zero }), Nat::Zero", (
                "cannot prove ensures contract for `mul_one` in the case `Nat::Succ`",
            )),
            NegativeControl("mul_one(prev);", "", (
                "cannot prove ensures contract for `mul_one` in the case `Nat::Succ`",
            )),
        ],
        source_directory="Nat.multiplication", replay=False,
    ),
    Port(
        "Nat.mul_two", "NatMultiplication", "natMulTwo",
        [
            NegativeControl("mul(a, Nat::Succ { prev: Nat::Succ { prev: Nat::Zero } }), add(a, a))",
                            "mul(a, Nat::Succ { prev: Nat::Succ { prev: Nat::Zero } }), a)", (
                "cannot prove ensures contract for `mul_two`",
            )),
            NegativeControl("mul_one(a);", "", (
                "cannot prove ensures contract for `mul_two`",
            )),
        ],
        source_directory="Nat.multiplication", replay=False,
    ),
    natural_product_port(
        "succ_mul", "natSuccMul",
        "mul(Nat::Succ { prev: a }, b), add(mul(a, b), b)",
        "mul(Nat::Succ { prev: a }, b), add(mul(a, b), a)", "succ_mul(a, prev);",
    ),
    natural_product_port(
        "mul_comm", "natMulComm",
        "mul(a, b), mul(b, a))",
        "mul(a, b), mul(b, b))", "succ_mul(prev, a);",
    ),
    natural_product_port(
        "add_mul", "natAddMul",
        "mul(add(a, b), c), add(mul(a, c), mul(b, c))",
        "mul(add(a, b), c), add(mul(a, c), mul(b, b))", "mul_add(c, a, b);", axioms=("propext",),
    ),
    natural_product_port(
        "two_mul", "natTwoMul",
        "Nat::Zero } }, a), add(a, a))",
        "Nat::Zero } }, a), a)", "one_mul(a);",
    ),
    natural_product_port(
        "mul_left_comm", "natMulLeftComm",
        "mul(a, mul(b, c)), mul(b, mul(a, c))",
        "mul(a, mul(b, c)), mul(b, mul(b, c))", "mul_comm(a, b);", axioms=("propext",),
    ),
    natural_product_port(
        "mul_right_comm", "natMulRightComm",
        "mul(mul(a, b), c), mul(mul(a, c), b)",
        "mul(mul(a, b), c), mul(mul(a, c), a)", "mul_comm(b, c);", axioms=("propext",),
    ),
    natural_product_port(
        "mul_mul_mul_comm", "natMulMulMulComm",
        "mul(mul(a, b), mul(c, d)), mul(mul(a, c), mul(b, d))",
        "mul(mul(a, b), mul(c, d)), mul(mul(a, c), mul(b, c))", "mul_left_comm(b, c, d);", axioms=("propext",),
    ),
    natural_power_port(
        "pow_zero", "natPowZero",
        ("pow(x, Nat::Zero)", "Nat::Succ { prev: Nat::Zero }"),
    ),
    natural_power_port(
        "pow_succ", "natPowSucc",
        ("pow(x, Nat::Succ { prev: n })", "mul(pow(x, n), x)"),
    ),
    natural_power_port(
        "pow_add_one", "natPowAddOne",
        ("pow(x, add(n, Nat::Succ { prev: Nat::Zero }))", "mul(pow(x, n), x)"),
    ),
    natural_power_port(
        "pow_one", "natPowOne",
        ("pow(x, Nat::Succ { prev: Nat::Zero })", "x"), "one_mul(x);", axioms=("propext",),
    ),
    natural_power_port(
        "pow_succ'", "natPowSuccPrime",
        ("pow(x, Nat::Succ { prev: n })", "mul(x, pow(x, n))"), "mul_comm(pow(x, n), x);",
    ),
    natural_power_port(
        "pow_add_one'", "natPowAddOnePrime",
        ("pow(x, add(n, Nat::Succ { prev: Nat::Zero }))", "mul(x, pow(x, n))"), "pow_succ_prime(x, n);",
    ),
    natural_power_port(
        "one_pow", "natOnePow",
        ("pow(Nat::Succ { prev: Nat::Zero }, n)", "Nat::Succ { prev: Nat::Zero }"), "one_pow(prev);",
    ),
    natural_power_port(
        "pow_two", "natPowTwo",
        ("pow(x, Nat::Succ { prev: Nat::Succ { prev: Nat::Zero } })", "mul(x, x)"), "pow_one(x);", axioms=("propext",),
    ),
    natural_power_port(
        "pow_add", "natPowAdd",
        ("pow(x, add(m, n))", "mul(pow(x, m), pow(x, n))"), "pow_add(x, m, prev);", axioms=("propext",),
    ),
    natural_power_port(
        "pow_add'", "natPowAddPrime",
        ("pow(x, add(m, n))", "mul(pow(x, n), pow(x, m))"), "mul_comm(pow(x, m), pow(x, n));", axioms=("propext",),
    ),
    natural_power_port(
        "pow_mul", "natPowMul",
        ("pow(x, mul(m, n))", "pow(pow(x, m), n)"), "pow_mul(x, m, prev);", axioms=("propext",),
    ),
    natural_power_port(
        "pow_mul'", "natPowMulPrime",
        ("pow(x, mul(m, n))", "pow(pow(x, n), m)"), "pow_mul(x, n, m);", axioms=("propext",),
    ),
    natural_power_port(
        "mul_pow", "natMulPow",
        ("pow(mul(x, y), n)", "mul(pow(x, n), pow(y, n))"), "mul_pow(x, y, prev);", axioms=("propext",),
    ),
    *natural_add_cancellation_ports(),
    *natural_distance_ports(),
    *natural_distance_bound_ports(),
    *natural_distance_scale_ports(),
    *private_distance_ports(),
    *superfactorial_ports(),
    *natural_unit_ports(),
    *integer_nat_abs_ports(),
    *first_prime_ports(),
    *positive_natural_ports(),
    *positive_coercion_ports(),
    *positive_nonzero_ports(),
    *positive_interval_ports(),
    *integer_unit_product_ports(),
    *integer_unit_classification_ports(),
    *integer_ordered_unit_ports(),
    *integer_sqrt_ports(),
    *natural_square_root_ports(),
    *partial_subtraction_ports(),
    *integer_square_order_ports(),
    integer_associated_port(),
    *natural_equivalence_ports(),
    *product_integer_cast_ports(),
    *product_natural_cast_ports(),
    *nonzero_natural_cast_ports(),
    *dependent_function_cast_ports(),
    *boolean_set_ports(),
    *natural_type_tag_ports(),
    natural_subtraction_port(
        "pred_zero", "natPredZero", "pred(Nat::Zero)", "Nat::Zero",
    ),
    natural_subtraction_port(
        "pred_succ", "natPredSucc", "pred(Nat::Succ { prev: n })", "n",
    ),
    natural_subtraction_port(
        "sub_zero", "natSubZero", "sub(n, Nat::Zero)", "n",
    ),
    natural_subtraction_port(
        "sub_succ", "natSubSucc", "sub(n, Nat::Succ { prev: m })", "pred(sub(n, m))",
    ),
    natural_subtraction_port(
        "sub_one", "natSubOne", "sub(n, Nat::Succ { prev: Nat::Zero })", "pred(n)",
    ),
    natural_subtraction_port(
        "pred_eq_sub_one", "natPredEqSubOne", "pred(n)", "sub(n, Nat::Succ { prev: Nat::Zero })",
    ),
    natural_subtraction_port(
        "zero_sub_one", "natZeroSubOne",
        "sub(Nat::Zero, Nat::Succ { prev: Nat::Zero })", "Nat::Zero",
    ),
    natural_subtraction_port(
        "add_one_sub_one", "natAddOneSubOne",
        "sub(|nat|::add(n, Nat::Succ { prev: Nat::Zero }), Nat::Succ { prev: Nat::Zero })", "n",
    ),
    natural_subtraction_port(
        "succ_sub_succ", "natSuccSubSucc",
        "sub(Nat::Succ { prev: n }, Nat::Succ { prev: m })", "sub(n, m)",
        "succ_sub_succ(n, prev);",
    ),
    natural_subtraction_port(
        "zero_sub", "natZeroSub", "sub(Nat::Zero, n)", "Nat::Zero",
        "zero_sub(prev);",
    ),
    natural_subtraction_port(
        "sub_self", "natSubSelf", "sub(n, n)", "Nat::Zero",
        "sub_self(prev);",
    ),
    natural_subtraction_port(
        "sub_add_eq", "natSubAddEq",
        "sub(a, |nat|::add(b, c))", "sub(sub(a, b), c)",
        "sub_add_eq(a, b, prev);", axioms=("propext",),
    ),
    natural_subtraction_port(
        "sub_sub", "natSubSub",
        "sub(sub(n, m), k)", "sub(n, |nat|::add(m, k))",
        "sub_add_eq(n, m, k);", axioms=("propext",),
    ),
    natural_subtraction_port(
        "add_sub_cancel", "natAddSubCancel",
        "sub(|nat|::add(n, m), m)", "n",
        "add_sub_cancel(n, prev);", axioms=("propext",),
    ),
    natural_subtraction_port(
        "add_sub_cancel_right", "natAddSubCancelRight",
        "sub(|nat|::add(a, b), b)", "a",
        "add_sub_cancel(a, b);", axioms=("propext",),
    ),
    natural_subtraction_port(
        "add_sub_cancel_left", "natAddSubCancelLeft",
        "sub(|nat|::add(n, m), n)", "m",
        "add_sub_cancel_left(prev, m);", axioms=("propext",),
    ),
    natural_subtraction_port(
        "sub_succ'", "natSubSuccPrime",
        "sub(m, Nat::Succ { prev: n })", "sub(sub(m, n), Nat::Succ { prev: Nat::Zero })",
    ),
    *fixed_width_comparison_ports(),
    *fixed_width_order_equivalences(),
    *fixed_width_mask_order_ports(),
    *fixed_width_min_max_ports(),
    *fixed_width_bound_ports(),
    *fixed_width_ring_ports(),
    *fixed_width_bitwise_ports(),
    *fixed_width_bitwise_extrema_ports(),
    *fixed_width_cancellation_ports(),
    *integer_order_ports("le_trans", "<=", "LeTrans"),
    *integer_order_ports("lt_trans", "<", "LtTrans"),
    Port(
        "Nat.add_comm", "NatAddComm", "natAddComm",
        [
            NegativeControl("add(a, b), add(b, a)", "add(a, b), b", (
                "cannot prove ensures contract for `add_comm` in the case `Nat::Zero`",
            )),
            NegativeControl("add_comm(a, prev);", "", (
                "cannot prove ensures contract for `add_comm` in the case `Nat::Succ`",
            )),
            NegativeControl("succ_add(prev, a);", "", (
                "cannot prove ensures contract for `add_comm` in the case `Nat::Succ`",
            )),
        ],
        replay=False,
    ),
    Port(
        "Bool.not_and", "BoolAlgebra", "boolNotAnd",
        [
            NegativeControl("ensures !(x && y) == (!x || !y)", "ensures !(x && y) == x", (
                "cannot prove ensures contract for exit from not_and",
            )),
            NegativeControl("transition !(x && y) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from not_and",
            )),
        ],
        source_directory="Bool.algebra",
        replay=False,
    ),
    Port(
        "Bool.not_or", "BoolAlgebra", "boolNotOr",
        [
            NegativeControl("ensures !(x || y) == (!x && !y)", "ensures !(x || y) == x", (
                "cannot prove ensures contract for exit from not_or",
            )),
            NegativeControl("transition !(x || y) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from not_or",
            )),
        ],
        source_directory="Bool.algebra",
        replay=False,
    ),
    Port(
        "Bool.and_or_distrib_left", "BoolAlgebra", "boolAndOrDistribLeft",
        [
            NegativeControl("ensures (x && (y || z)) == ((x && y) || (x && z))", "ensures (x && (y || z)) == x", (
                "cannot prove ensures contract for exit from and_or_distrib_left",
            )),
            NegativeControl("transition (x && (y || z)) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from and_or_distrib_left",
            )),
        ],
        source_directory="Bool.algebra",
        replay=False,
    ),
    Port(
        "Bool.and_or_distrib_right", "BoolAlgebra", "boolAndOrDistribRight",
        [
            NegativeControl("ensures ((x || y) && z) == ((x && z) || (y && z))", "ensures ((x || y) && z) == z", (
                "cannot prove ensures contract for exit from and_or_distrib_right",
            )),
            NegativeControl("transition ((x || y) && z) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from and_or_distrib_right",
            )),
        ],
        source_directory="Bool.algebra",
        replay=False,
    ),
    Port(
        "Bool.or_and_distrib_left", "BoolAlgebra", "boolOrAndDistribLeft",
        [
            NegativeControl("ensures (x || (y && z)) == ((x || y) && (x || z))", "ensures (x || (y && z)) == x", (
                "cannot prove ensures contract for exit from or_and_distrib_left",
            )),
            NegativeControl("transition (x || (y && z)) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from or_and_distrib_left",
            )),
        ],
        source_directory="Bool.algebra",
        replay=False,
    ),
    Port(
        "Bool.or_and_distrib_right", "BoolAlgebra", "boolOrAndDistribRight",
        [
            NegativeControl("ensures ((x && y) || z) == ((x || z) && (y || z))", "ensures ((x && y) || z) == z", (
                "cannot prove ensures contract for exit from or_and_distrib_right",
            )),
            NegativeControl("transition ((x && y) || z) { true -> yes(), false -> no() }", "", (
                "cannot prove ensures contract for exit from or_and_distrib_right",
            )),
        ],
        source_directory="Bool.algebra",
        replay=False,
    ),
    Port(
        "Bool.and_comm", "BoolAndComm", "boolAndComm",
        [
            NegativeControl("(y && x)", "(y || x)", (
                "cannot prove ensures contract for exit from and_comm", "x && y == y || x",
            )),
        ],
    ),
    Port(
        "Bool.and_assoc", "BoolAndAssoc", "boolAndAssoc",
        [
            NegativeControl("(y && z)", "(y || z)", (
                "cannot prove ensures contract for exit from and_assoc", "x && y && z == x && y || z",
            )),
        ],
    ),
    Port(
        "Eq.trans", "EqTrans", "eqTrans",
        [
            NegativeControl("requires |proof|::Identity::<T>($y, $z)", "", (
                "cannot prove ensures contract for exit from eq_trans",
                "no available equality proves the stated Identity",
            )),
        ],
        source_name="generic.omg",
        replay=False,
    ),
    Port(
        "Eq.trans.Bool", "EqTrans", "eqTransBool",
        [
            NegativeControl("ensures x == z", "ensures x != z", (
                "cannot prove ensures contract for exit from eq_trans", "x != z",
            )),
            NegativeControl("requires y == z", "", (
                "cannot prove ensures contract for exit from eq_trans", "x == z",
            )),
        ],
    ),
    Port(
        "List.length_reverse", "ListLengthReverse", "listLengthReverseType",
        [
            NegativeControl(
                "length::<T>(reverse::<T>(xs)), length::<T>(xs)",
                "length::<T>(reverse::<T>(xs)), Nat::Succ { prev: length::<T>(xs) }",
                ("cannot prove ensures contract for `length_reverse`", "no available equality"),
            ),
            NegativeControl("length_reverse_aux::<T>(xs, List::Nil);", "", (
                "cannot prove ensures contract for `length_reverse`", "no available equality",
            )),
            NegativeControl("length_reverse_aux::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `length_reverse_aux` in the case", "::Cons`",
            )),
            NegativeControl("zero_add(length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_reverse_aux` in the case", "::Nil`",
            )),
            NegativeControl("succ_add(length::<T>(tail), length::<T>(ys));", "", (
                "cannot prove ensures contract for `length_reverse_aux` in the case", "::Cons`",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverse_append", "ListReverseAppend", "listReverseAppendType",
        [
            NegativeControl(
                "append::<T>(reverse::<T>(ys), reverse::<T>(xs))",
                "append::<T>(reverse::<T>(xs), reverse::<T>(ys))",
                ("cannot prove ensures contract for `reverse_append`", "no available equality"),
            ),
            NegativeControl("aux_inputs::<T>(tail, ys, List::Cons { head: head, tail: acc });", "", (
                "cannot prove ensures contract for `aux_inputs` in the case", "::Cons`",
            )),
            NegativeControl("aux_suffix::<T>(tail, List::Cons { head: head, tail: acc }, suffix);", "", (
                "cannot prove ensures contract for `aux_suffix` in the case", "::Cons`",
            )),
            NegativeControl("aux_inputs::<T>(xs, ys, List::Nil);", "", (
                "cannot prove ensures contract for `reverse_append`", "no available equality",
            )),
            NegativeControl("aux_suffix::<T>(ys, List::Nil, reverse::<T>(xs));", "", (
                "cannot prove ensures contract for `reverse_append`", "no available equality",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverseAux_eq_append", "ListReverseLaws", "listReverseAuxEqAppend",
        [
            NegativeControl("aux_suffix::<T>(xs, List::Nil, ys);", "", (
                "cannot prove ensures contract for `reverse_aux_eq_append`", "no available equality",
            )),
            NegativeControl("aux_suffix::<T>(tail, List::Cons { head: head, tail: acc }, suffix);", "", (
                "cannot prove ensures contract for `aux_suffix` in the case", "::Cons`",
            )),
        ],
        source_directory="List.reverse_laws", axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.reverse_cons", "ListReverseLaws", "listReverseCons",
        [
            NegativeControl("append::<T>(reverse::<T>(xs), List::Cons { head: a, tail: List::Nil })",
                            "List::Cons { head: a, tail: reverse::<T>(xs) }", (
                "cannot prove ensures contract for `reverse_cons`", "no available equality",
            )),
            NegativeControl("reverse_aux_eq_append::<T>(xs, List::Cons { head: a, tail: List::Nil });", "", (
                "cannot prove ensures contract for `reverse_cons`", "no available equality",
            )),
        ],
        source_directory="List.reverse_laws", axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.reverse_singleton", "ListReverseLaws", "listReverseSingleton",
        [
            NegativeControl("reverse::<T>(List::Cons { head: a, tail: List::Nil }), List::Cons { head: a, tail: List::Nil }",
                            "reverse::<T>(List::Cons { head: a, tail: List::Nil }), List::Cons { head: a, tail: List::Cons { head: a, tail: List::Nil } }", (
                "cannot prove ensures contract for `reverse_singleton`", "no available equality",
            )),
        ],
        source_directory="List.reverse_laws", axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.reverse_concat", "ListReverseLaws", "listReverseConcat",
        [
            NegativeControl("List::Cons { head: a, tail: reverse::<T>(xs) })",
                            "List::Cons { head: a, tail: xs })", (
                "cannot prove ensures contract for `reverse_concat`", "no available equality",
            )),
            NegativeControl("aux_inputs::<T>(xs, List::Cons { head: a, tail: List::Nil }, List::Nil);", "", (
                "cannot prove ensures contract for `reverse_concat`", "no available equality",
            )),
        ],
        source_directory="List.reverse_laws", axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.reverseAux_reverseAux_nil", "ListReverseLaws", "listReverseAuxReverseAuxNil",
        [
            NegativeControl("reverse_aux::<T>(ys, xs))", "reverse_aux::<T>(xs, ys))", (
                "cannot prove ensures contract for `aux_twice`", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice` in the case", "::Cons`",
            )),
        ],
        source_directory="List.reverse_reverse", axiom_dependencies=("propext",), replay=False,
    ),
    Port(
        "List.reverse_nil", "ListReverseLaws", "listReverseNil",
        [
            NegativeControl(
                "reverse_nil<T>()\nensures |proof|::Identity::<List<T>>(reverse::<T>(nil::<T>()), nil::<T>())",
                "reverse_nil<T>(ys: List<T>)\nensures |proof|::Identity::<List<T>>(reverse::<T>(nil::<T>()), ys)",
                ("cannot prove ensures contract for `reverse_nil`", "no available equality"),
            ),
        ],
        source_directory="List.reverse_laws", replay=False,
    ),
    Port(
        "List.reverse_reverse", "ListReverseReverse", "listReverseReverseType",
        [
            NegativeControl("reverse::<T>(reverse::<T>(xs)), xs", "reverse::<T>(xs), xs", (
                "cannot prove ensures contract for `reverse_reverse`", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice`", "::Cons", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(xs, List::Nil);", "", (
                "cannot prove ensures contract for `reverse_reverse`", "no available equality",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverse_reverse.instances", "ListReverseReverse", "listReverseReverseInstances",
        [
            NegativeControl("reverse::<T>(reverse::<T>(xs)), xs", "reverse::<T>(xs), xs", (
                "cannot prove ensures contract for `reverse_reverse", "no available equality",
            )),
            NegativeControl("aux_twice::<T>(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice", "::Cons", "no available equality",
            )),
            NegativeControl("reverse::<bool>(reverse::<bool>(xs)), xs", "reverse::<bool>(xs), xs", (
                "cannot prove ensures contract for `demand_bool`", "no available equality",
            )),
            NegativeControl("reverse::<u64>(reverse::<u64>(xs)), xs", "reverse::<u64>(xs), xs", (
                "cannot prove ensures contract for `demand_u64`", "no available equality",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
    Port(
        "List.reverse_reverse.UInt64", "ListReverseReverse", "listReverseReverseUInt64",
        [
            NegativeControl("reverse(reverse(xs)), xs", "reverse(xs), xs", (
                "cannot prove ensures contract for `reverse_reverse`",
                "no available equality proves the stated Identity",
            )),
            NegativeControl("aux_twice(tail, List::Cons { head: head, tail: ys });", "", (
                "cannot prove ensures contract for `aux_twice` in the case", "::Cons",
                "no available equality proves the stated Identity",
            )),
        ],
        axiom_dependencies=("propext",),
        replay=False,
    ),
)


def run(args, *, cwd=ROOT, env=None, expected=(0,)):
    result = subprocess.run(
        args, cwd=cwd, env=env, stdin=subprocess.DEVNULL,
        stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
        encoding="utf-8", errors="replace",
    )
    if result.returncode not in expected:
        raise RuntimeError(
            f"{subprocess.list2cmdline([str(x) for x in args])} exited "
            f"{result.returncode} (expected {expected})\n{result.stdout}"
        )
    return result.stdout


def lean_toolchain():
    lean = shutil.which(os.environ.get("LEAN") or "lean")
    if not lean:
        raise RuntimeError("Install elan or set LEAN to the pinned lean executable.")
    lean = os.path.abspath(lean)
    version = run([lean, "--version"])
    if LEAN_COMMIT not in version:
        raise RuntimeError(f"Expected Lean commit {LEAN_COMMIT}. Got {version.strip()}")
    print(version.strip(), flush=True)
    return lean, version.strip()


def pinned_checkout(checkout, url, revision):
    if not re.fullmatch(r"[0-9a-f]{40}", revision):
        raise RuntimeError(f"Expected a full Git commit hash for {checkout.name}.")
    if not checkout.exists():
        checkout.parent.mkdir(parents=True, exist_ok=True)
        run(["git", "init", checkout])
        run(["git", "remote", "add", "origin", url], cwd=checkout)
    root = Path(run(["git", "rev-parse", "--show-toplevel"], cwd=checkout).strip())
    if root.resolve() != checkout.resolve():
        raise RuntimeError(f"Expected a separate Git checkout at {checkout}.")
    if run(["git", "status", "--porcelain"], cwd=checkout).strip():
        raise RuntimeError(f"The checkout at {checkout} has local changes. Preserve them before verification.")
    current = run(["git", "rev-parse", "--verify", "--quiet", "HEAD"], cwd=checkout, expected=(0, 1))
    if current.strip() != revision:
        available = run(["git", "rev-parse", "--verify", "--quiet", revision + "^{commit}"],
                        cwd=checkout, expected=(0, 1))
        if available.strip() != revision:
            run(["git", "fetch", "--depth=1", "origin", revision], cwd=checkout)
        run(["git", "checkout", "--detach", revision], cwd=checkout)
    return revision


def prepare_mathlib(lean, modules):
    checkout = ROOT / ".out" / "upstream" / "mathlib4"
    revision = pinned_checkout(checkout, "https://github.com/leanprover-community/mathlib4.git",
                               (ROOT / "mathlib-revision").read_text().strip())
    if (checkout / "lean-toolchain").read_text().strip() != (ROOT / "lean-toolchain").read_text().strip():
        raise RuntimeError("The mathlib checkout requires a different Lean toolchain.")
    tools = Path(run([lean, "--print-prefix"]).strip()) / "bin"
    env = dict(os.environ, PATH=str(tools) + os.pathsep + os.environ.get("PATH", ""))
    lake = tools / ("lake.exe" if os.name == "nt" else "lake")
    print(f"Preparing mathlib {revision}", flush=True)
    run([lake, "exe", "cache", "get", *sorted(modules)], cwd=checkout, env=env)
    return checkout, lake, env


def prepare_compiler(revision=None):
    if revision is None:
        revision = (ROOT / "omega-revision").read_text().strip()
    pinned_checkout(COMPILER, "https://github.com/CathedralOS/Omega.git", revision)
    print(f"Building Omega {revision}", flush=True)
    return build_executable("omega", "-p", "omega")


def build_executable(name, *options):
    build = run(["mbx", "build", *options, "--message-format=json"], cwd=COMPILER)
    for line in build.splitlines():
        if line.startswith("{"):
            item = json.loads(line)
            if (item.get("reason") == "compiler-artifact" and item["target"]["name"] == name
                    and item.get("executable")):
                return Path(item["executable"])
    raise RuntimeError(f"The build did not report the {name} executable.\n{build[-3000:]}")


def prepare_receiver():
    return build_executable(
        "omega-proof-receiver", "--locked", "--manifest-path", ROOT / "receiver" / "Cargo.toml",
        "--bin", "omega-proof-receiver",
    )


def source_tree_inputs(root):
    """Fingerprint the local files Omega can read, including unnamed sibling imports."""
    files = []
    pending = [root]
    while pending:
        entry = pending.pop()
        if entry.is_symlink():
            return None
        if entry.is_dir():
            files.append((entry.relative_to(root), entry.stat().st_ctime_ns, None))
            pending.extend(entry.iterdir())
        elif entry.is_file():
            files.append((entry.relative_to(root), entry.stat().st_ctime_ns, hashlib.sha256(entry.read_bytes()).digest()))
        else:
            return None
    return tuple(sorted(files))


def executable_identity(path):
    stat = path.stat()
    return stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns


class PositiveSourceChecks:
    def __init__(self, omega, library):
        self.omega = omega
        self.library = library
        self.library_inputs = source_tree_inputs(library)
        self.executable = executable_identity(omega)
        self.reports = {}
        self.invocations = 0
        self.reused = 0

    def check_compiler(self):
        if executable_identity(self.omega) != self.executable:
            raise RuntimeError(f"The Omega executable changed during verification: {self.omega}")

    def finish(self):
        self.check_compiler()
        if self.library_inputs != source_tree_inputs(self.library):
            raise RuntimeError(f"The Omega library changed during verification: {self.library}")
        print(f"Omega positive source checks: {self.invocations} executed, {self.reused} reused.")

    def check(self, omega, source, dependencies, env):
        self.check_compiler()
        args = ("mbx", "exec", str(omega), "--check", source.name)
        cwd = source.parent
        # An authored Build or a lock can admit dependencies outside the case and SDK.
        cacheable = (omega == self.omega and Path(env["OMEGA_LIBRARY_ROOT"]) == self.library
                     and self.library_inputs is not None
                     and all(not Path(dep).is_absolute() and ".." not in Path(dep).parts for dep in dependencies)
                     and not any((cwd / name).exists() for name in ("build.omg", "omega.lock")))
        local = source_tree_inputs(cwd) if cacheable else None
        key = (args, cwd, tuple(sorted(env.items())), dependencies, local)
        if local is not None and key in self.reports:
            self.reused += 1
            return self.reports[key]
        self.invocations += 1
        report = run(args, cwd=cwd, env=env)
        if local is not None:
            if source_tree_inputs(cwd) != local:
                raise RuntimeError(f"Inputs changed during Omega's positive check of {source}.")
            self.reports[key] = report
        return report


def report_progress(message):
    with PROGRESS_LOCK:
        print(message, flush=True)


def verify_port(port, lean, version, omega, out, mathlib=None, lean_reports=None, positive_checks=None, receiver=None, *, lean_lock=None):
    source = ROOT / "proofs" / (port.source_directory or port.name) / port.source_name
    wrapper = ROOT / "lean" / f"{port.lean_file}.lean"
    if lean_reports is None:
        lean_reports = {}
    if port.mathlib_module and mathlib is None:
        raise RuntimeError(f"{port.name} requires the pinned mathlib checkout.")
    lean_environment = None
    if port.mathlib_module:
        checkout, lake, env = mathlib
        lean_environment = (checkout, lake, tuple(sorted(env.items())))
    with lean_lock if lean_lock is not None else nullcontext():
        key = (wrapper, wrapper.read_bytes(), lean, version, lean_environment)
        if key not in lean_reports:
            if port.mathlib_module:
                lean_report = run([lake, "env", lean, wrapper], cwd=checkout, env=env)
            else:
                lean_report = run([lean, wrapper])
            lean_reports[key] = lean_report
        lean_report = lean_reports[key]
    (out / "lean.log").write_text(f"{version}\n{lean_report}", encoding="utf-8")
    if port.lean_type:
        signature = f"OmegaProofs.{port.lean_theorem} : {port.lean_type}"
        if not any(line.removeprefix("@") == signature for line in lean_report.splitlines()):
            raise RuntimeError(f"Unexpected Lean type for {port.name}. Expected {signature}")
    text = source.read_text(encoding="utf-8")
    controls = port.controls
    if port.compiled_boolean_form:
        controls = check_boolean_statement(port, lean_report, text)
    elif port.compiled_integer_form:
        controls = check_integer_statement(port, lean_report, text)
    else:
        dependencies = ("depends on axioms: [" + ", ".join(port.axiom_dependencies) + "]"
                        if port.axiom_dependencies else "does not depend on any axioms")
        if f"'OmegaProofs.{port.lean_theorem}' {dependencies}" not in lean_report.splitlines():
            raise RuntimeError(f"Unexpected Lean axiom report for {port.name}:\n{lean_report}")
    env = dict(os.environ, OMEGA_LIBRARY_ROOT=str(COMPILER / "source" / "library"))

    def compiler(*args, expected=(0,)):
        return run(["mbx", "exec", str(omega), *args], cwd=source.parent, env=env, expected=expected)

    if positive_checks is None:
        report = compiler("--check", source.name)
    else:
        report = positive_checks.check(omega, source, port.source_dependencies, env)
        if source.read_text(encoding="utf-8") != text:
            raise RuntimeError(f"Source changed during verification of {port.name}: {source}")
    (out / "omega-check.log").write_text(report, encoding="utf-8")
    for index, control in enumerate(controls, 1):
        if text.count(control.original) != 1:
            raise RuntimeError(f"Expected one occurrence of {control.original!r} in {source}.")
        negative = out / f"negative-{index}"
        negative.mkdir()
        for dependency in port.source_dependencies:
            shutil.copyfile(source.parent / dependency, negative / dependency)
        twin = negative / source.name
        twin.write_text(text.replace(control.original, control.replacement), encoding="utf-8")
        refusal = compiler("--check", str(twin), expected=(1, 2))
        (negative / "omega-refusal.log").write_text(refusal, encoding="utf-8")
        if not all(fragment in refusal for fragment in control.refusal):
            raise RuntimeError(f"Unexpected negative-control diagnostic for {twin}.\n{refusal}")
    if not (port.replay or port.run_source):
        report_progress(f"{port.name} passed Lean and Omega source checks and its negative controls. "
              f"Evidence: {out}")
        return
    artifact = out / "theorem.psi"
    compiler("--emit-psi", str(artifact), source.name if port.run_source else port.saved_caller)
    execution = compiler("run", str(artifact))
    (out / "omega-run.log").write_text(execution, encoding="utf-8")
    if "Psi exit 0" not in execution.splitlines():
        raise RuntimeError(f"The saved caller did not exit successfully:\n{execution}")
    if not port.replay:
        report_progress(f"{port.name} passed Lean, Omega and its negative controls. Its saved caller returned Psi exit 0. "
              f"Evidence: {out}")
        return
    if receiver is None:
        receiver = prepare_receiver()
    replay = run(["mbx", "exec", receiver, port.name, artifact], cwd=COMPILER, env=env)
    (out / "omega-replay.log").write_text(replay, encoding="utf-8")
    report_progress(f"{port.name} passed Lean verification, Psi execution, saved-proof replay, "
          f"and its negative controls. Evidence: {out}")


def source_batches(ports, jobs):
    if jobs < 1:
        raise ValueError("jobs must be positive")
    if jobs == 1 or not ports:
        return [ports]
    groups = {}
    for port in ports:
        key = (port.source_directory or port.name, port.source_name)
        groups.setdefault(key, []).append(port)
    batches = [[] for _ in range(min(jobs, len(groups)))]
    for group in sorted(groups.values(), key=len, reverse=True):
        min(batches, key=len).extend(group)
    return batches


def verify(omega_revision=None, jobs=1):
    lean, version = lean_toolchain()
    omega = prepare_compiler(omega_revision)
    receiver = prepare_receiver()
    receiver_identity = executable_identity(receiver)
    modules = {port.mathlib_module for port in PORTS if port.mathlib_module}
    mathlib = prepare_mathlib(lean, modules) if modules else None
    output_base = ROOT / ".out"
    output_base.mkdir(exist_ok=True)
    out = Path(tempfile.mkdtemp(prefix="verification-", dir=output_base))
    batches = source_batches(PORTS, jobs)
    # One lock per wrapper lets independent Lean modules compile concurrently.
    upstream = {name: ({}, Lock()) for name in {port.lean_file for port in PORTS}}
    checks = [PositiveSourceChecks(omega, COMPILER / "source" / "library") for _ in batches]

    def check_batch(ports, positive_checks):
        for port in ports:
            directory = out / port.name
            directory.mkdir()
            reports, lock = upstream[port.lean_file]
            verify_port(port, lean, version, omega, directory, mathlib, reports, positive_checks, receiver,
                        lean_lock=lock)

    if len(batches) == 1:
        check_batch(batches[0], checks[0])
    else:
        with ThreadPoolExecutor(max_workers=len(batches)) as workers:
            list(workers.map(check_batch, batches, checks))

    verify_artifact_substitutions(out, receiver)
    if executable_identity(receiver) != receiver_identity:
        raise RuntimeError(f"The proof receiver changed during verification: {receiver}")
    for cache in checks:
        cache.finish()


def verify_artifact_substitutions(out, receiver=None):
    if receiver is None:
        receiver = prepare_receiver()

    def refuse(requested, supplied, log):
        report = run(
            ["mbx", "exec", receiver, requested, out / supplied / "theorem.psi"],
            cwd=COMPILER, expected=(1,),
        )
        log.write_text(report, encoding="utf-8")
        if "unexpected theorem contract" not in report:
            raise RuntimeError(f"Receiver did not reject {supplied} as {requested}:\n{report}")

    refuse("Eq.trans.Bool", "Bool.and_assoc", out / "cross-theorem-refusal.log")
    for index, width in enumerate(INTEGER_WIDTHS):
        other_width = INTEGER_WIDTHS[(index + 1) % len(INTEGER_WIDTHS)]
        for prefix, other_prefix in (("UInt", "Int"), ("Int", "UInt")):
            for theorem, other_relation in (("lt_trans", "le_trans"), ("le_trans", "lt_trans")):
                port = f"{prefix}{width}.{theorem}"
                for kind, supplied in (
                    ("width", f"{prefix}{other_width}.{theorem}"),
                    ("sign", f"{other_prefix}{width}.{theorem}"),
                    ("relation", f"{prefix}{width}.{other_relation}"),
                ):
                    refuse(port, supplied, out / port / f"cross-{kind}-refusal.log")
    for expected, supplied, label in (
        ("UInt8.left_le_or", "UInt8.and_le_left", "bound-operation"),
        ("UInt64.and_le_left", "UInt8.and_le_left", "bound-width"),
        ("UInt8.and_comm", "UInt8.and_le_left", "bound-relation"),
        ("Int8.or_comm", "Int8.and_comm", "operation"),
        ("UInt8.and_comm", "Int8.and_comm", "signedness"),
        ("Int16.and_comm", "Int8.and_comm", "width"),
        ("Int8.xor_self", "UInt16.xor_self", "carrier"),
    ):
        refuse(expected, supplied, out / supplied / f"word-{label}-refusal.log")
    print("Receiver refused the cross-theorem, cross-width, cross-sign and cross-relation substitutions.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--omega-revision", metavar="COMMIT",
                        help="Check this full Omega commit hash instead of the repository pin")
    parser.add_argument("--jobs", type=int, default=1, help="Number of proof batches to check concurrently")
    args = parser.parse_args()
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    try:
        verify(args.omega_revision, args.jobs)
    except (OSError, RuntimeError) as error:
        sys.exit(str(error))
