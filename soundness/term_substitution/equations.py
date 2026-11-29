"""Read the two Verus syntax equations and render them over Lean finite families."""
import re


def equation(source, name):
    match = re.findall(rf"^spec fn {name}\(.*?^\}}", source, re.M | re.S)
    if len(match) != 1:
        raise ValueError(f"Expected one recursive {name} equation")
    compact = "".join(match[0].split())
    arg = {"lift": "k:nat", "replace": "a:Tree"}[name]
    prefix = f"specfn{name}(t:Tree,d:nat,{arg})->Treedecreasest{{matcht{{Tree::Var(i)=>"
    if not compact.startswith(prefix):
        raise ValueError(f"Unexpected {name} signature or first constructor")
    var, separator, node = compact[len(prefix):].partition(",Tree::Node(tag,xs)=>")
    if not separator:
        raise ValueError(f"Expected the node equation for {name}")
    # Fin arity has exactly the valid sequence indices. The arbitrary() value
    # in the Verus sequence lambda occurs only outside that range.
    slot = (
        r"Tree::Node\(tag,Seq::new\(xs.len\(\),\|j:int\|if0<=j<xs.len\(\)"
        r"\{\(xs\[j\].0,(\w+)\(xs\[j\].1,(d(?:\+xs\[j\].0)?),(\w+)\)\)\}"
        r"else\{arbitrary\(\)\}\)\),\}\}"
    )
    children = re.fullmatch(slot, node)
    if not children or children[1] != name:
        raise ValueError(f"Unrecognized ordered children for {name}")
    depth = {"d": "d", "d+xs[j].0": "(d+b i)"}[children[2]]
    recursion = f".node z n b (fun i => {name} (c i) {depth} {children[3]})"
    if name == "lift":
        arms = re.fullmatch(r"Tree::Var\(ifi(<|<=)d\{i\}else\{i\+(\w+)\}\)", var)
        if not arms:
            raise ValueError("Unrecognized lift variable equation")
        variable = f".var (if i {arms[1]} d then i else i+{arms[2]})"
        signature = "(t : Tree) (d k : Nat)"
    else:
        arms = re.fullmatch(
            r"ifi(<|<=)d\{Tree::Var\(i\)\}elseifi==d\{lift\(a,(\w+),(\w+)\)\}"
            r"else\{Tree::Var\(\(i-(\d+)\)asnat\)\}", var
        )
        if not arms:
            raise ValueError("Unrecognized substitute variable equation")
        variable = (f"if i {arms[1]} d then .var i else if i = d then "
                    f"lift a {arms[2]} {arms[3]} else .var (i-{arms[4]})")
        signature = "(t : Tree) (d : Nat) (a : Tree)"
    return (f"def {name} {signature} : Tree :=\n  match t with\n"
            f"  | .var i => {variable}\n  | .node z n b c => {recursion}")
