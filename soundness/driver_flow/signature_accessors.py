"""Check the compiled library operations used as atoms in the ordinary signature loop."""

import re

from soundness.driver_flow.mir import Graph, only
from soundness.driver_flow.signature_mir import State, execute, require
from soundness.typing.compiled_leaf import arguments, call


class Accessors(State):
    def assignment(self, rhs):
        layouts = {
            "Signature": ("declarations", "constructors", "recursors"),
            "typing::Context": ("bindings", "level_arity", "signature"),
            "signature::Declaration": ("level_arity", "ty", "body", "kind"),
        }
        for kind, wanted in layouts.items():
            if rhs.startswith(kind + " {"):
                fields = rhs.removeprefix(kind + " { ").removesuffix(" }").split(", ")
                pairs = [field.split(": ", 1) for field in fields]
                require(
                    tuple(k for k, _ in pairs) == wanted,
                    f"changed {kind} aggregate fields",
                )
                return (kind, *(self.value(v) for _, v in pairs))
        if rhs == "Option::<Handle<Term>>::None":
            return ("None",)
        if rhs == "DeclarationKind::Ordinary":
            return ("Ordinary",)
        return super().assignment(rhs)

    def call(self, name, args):
        if name in {
            "<u32 as Clone>::clone",
            "<Handle<Term> as Clone>::clone",
            "<Option<Handle<Term>> as Clone>::clone",
            "<DeclarationKind as Clone>::clone",
            "<Vec<Handle<Term>> as Clone>::clone",
            "<Rc<Vec<signature::Declaration>> as Clone>::clone",
            "<Rc<HashMap<u32, ConstructorInfo>> as Clone>::clone",
            "<Rc<HashMap<u32, RecursorInfo>> as Clone>::clone",
            "<Rc<Vec<signature::Declaration>> as Deref>::deref",
        }:
            return args[0]
        if name == "<Signature as Default>::default" or name == "Signature::new":
            return ("Signature", "empty-rows", "empty-ctors", "empty-recursors")
        for label, ty in (
            ("empty-rows", "Vec<signature::Declaration>"),
            ("empty-ctors", "HashMap<u32, ConstructorInfo>"),
            ("empty-recursors", "HashMap<u32, RecursorInfo>"),
        ):
            if name == f"<Rc<{ty}> as Default>::default":
                return label
        if name == "Vec::<Handle<Term>>::new":
            return "empty-bindings"
        if name == "Vec::<signature::Declaration>::len":
            return ("length", *args)
        if name == "Rc::<Vec<signature::Declaration>>::make_mut":
            return ("writable", *args)
        if name == "Vec::<signature::Declaration>::push":
            self.calls.append(("push", *args))
            return "unit"
        if name == "Option::<Handle<Term>>::Some":
            return ("Some", *args)
        return super().call(name, args)


def check(mir):
    signature = ("Signature", "prefix-rows", "ctors", "recursors")
    empty = ("Signature", "empty-rows", "empty-ctors", "empty-recursors")
    context = ("typing::Context", "bindings", "arity", "old-signature")
    field_values = ("arity", "type", ("Some", "body"), ("Ordinary",))
    decl = ("signature::Declaration", *field_values)

    def checked(owner, name, parameters, first, inputs, expected, effects=()):
        pattern = rf"^fn {owner}::<impl at [^\n>]+>::{name}\({parameters}\) -> {re.escape(first)} \{{.*?^\}}"
        body = only(
            re.findall(pattern, mir, re.MULTILINE | re.DOTALL),
            f"compiled {owner}::{name}",
        )
        graph = Graph(body)
        state = Accessors({f"_{i}": v for i, v in enumerate(inputs, 1)})
        require(
            execute(graph, state) == expected and state.calls == list(effects),
            f"compiled {owner}::{name} does not preserve its modeled fields and effects",
        )
        return graph

    checked("signature", "default", "", "Signature", (), empty)
    checked("signature", "new", "", "Signature", (), empty)
    push = checked(
        "signature",
        "push",
        r"_1: &mut Signature, _2: signature::Declaration",
        "()",
        (signature, decl),
        "unit",
        [("push", ("writable", "prefix-rows"), decl)],
    )
    # Equal cloned signatures have distinct write locations.
    mutable = call(push, r"Rc::<Vec<signature::Declaration>>::make_mut")
    append = call(push, r"Vec::<signature::Declaration>::push")
    require(
        arguments(push, mutable)
        == ("((*_1).0: std::rc::Rc<std::vec::Vec<signature::Declaration>>)",)
        and arguments(push, append) == (push.origin(mutable[1]), "_2"),
        "the appended row must reach the original signature's declarations field",
    )
    checked(
        "signature",
        "len",
        "_1: &Signature",
        "usize",
        (signature,),
        ("length", "prefix-rows"),
    )
    checked(
        "signature",
        "declarations",
        "_1: &Signature",
        "&[signature::Declaration]",
        (signature,),
        "prefix-rows",
    )
    checked(
        "signature", "clone", "_1: &Signature", "Signature", (signature,), signature
    )
    checked(
        "signature",
        "clone",
        "_1: &signature::Declaration",
        "signature::Declaration",
        (decl,),
        decl,
    )
    checked(
        "signature",
        "definition",
        r"[^\n)]*",
        "signature::Declaration",
        ("arity", "type", "body"),
        decl,
    )
    checked(
        "signature",
        "assumption",
        r"[^\n)]*",
        "signature::Declaration",
        ("arity", "type"),
        ("signature::Declaration", "arity", "type", ("None",), ("Ordinary",)),
    )
    checked(
        "typing",
        "with_level_arity",
        "_1: u32",
        "typing::Context",
        ("arity",),
        ("typing::Context", "empty-bindings", "arity", empty),
    )
    checked(
        "typing",
        "with_signature",
        "_1: &typing::Context, _2: Signature",
        "typing::Context",
        (context, signature),
        ("typing::Context", "bindings", "arity", signature),
    )
