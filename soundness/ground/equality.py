"""Specialize Rust's graph and universe comparators to nodes without children."""

from soundness.application.check import change, one
from soundness.structural.check import loop_expressions


def structural(term):
    ops = loop_expressions(term)
    # A nonidentical pair is the sole entry in a fresh worklist and visited set.
    # Empty subterm lists make its only possible successor the empty worklist.
    layout = {
        "ROOT_TEST": "left==right",
        "PENDING": "vec![(left,right)]",
        "SET": "HashSet::new()",
        "POP": "pending.pop()",
        "SEEN": "l==r||!complete.insert((l,r))",
        "LEFT_NODE": "self.node(l)",
        "RIGHT_NODE": "self.node(r)",
        "MISMATCH": "!left_node.payloads_equal(right_node)",
        "CHILD_TEST": "lc!=rc",
        "PUSH": "pending.push((lc,rc))",
    }
    if any(ops[key] != expected for key, expected in layout.items()):
        raise ValueError("Review the atomic specialization of structurally_equal_dag")
    payload = one(
        term, r"fn payloads_equal\(&self, other: &Term\) -> bool \{(.*?)^        \}"
    )
    sorts = one(payload, r"\(Term::Sort\(left\), Term::Sort\(right\)\) => (.*?),")
    nullary = one(payload, r"(\(Term::Two, Term::Two\).*?=> .*?,)\s*_ =>")
    mismatch = one(payload, r"_ => (.*?),")
    # The sort payload is the pair of kind and literal level. Rust's derived
    # equality compares both, while the physical fast path compares handles.
    return (
        """
fn payload(left_atom:Atom,right_atom:Atom)->(r:bool)
    ensures r==(left_atom==right_atom),
{
    match (left_atom,right_atom) {
        (Atom::Universe(k,l),Atom::Universe(j,r))=>{
            let left=(k,l);let right=(j,r); """
        + sorts
        + """
        },
        """
        + nullary.replace("Term::", "Atom::")
        + """
        _=>"""
        + mismatch
        + """
    }
}
fn structural(left:Handle,right:Handle,rows:Ghost<Rows>)->(r:bool)
    requires backed(rows@,left),backed(rows@,right),
    ensures r==(left.row==right.row),
{
    if left.identity==right.identity {return """
        + ops["ROOT_RESULT"]
        + """;}
    if !payload(left.row,right.row) {return """
        + ops["MISMATCH_RESULT"]
        + """;}
    """
        + ops["SUCCESS"]
        + """
}"""
    )


def literal_levels(term):
    normal = one(term, r"fn normal_form\(root: &Level\) -> NormalLevel \{(.*?)^    \}")
    init = one(normal, r"constant: (\d+),\s*offsets: BTreeMap::new\(\),")
    offset = one(normal, r"let mut current = \(root, (\d+u64)\);")
    update = one(
        normal, r"Level::Constant\(value\) => \{\s*form.constant = ([^\n]+)\s*\}"
    )
    one(normal, r"None => break,")
    one(
        normal,
        r"if form\s*\.offsets\s*\.values\(\)\s*\.max\(\)\s*\.is_some_and\(\|offset\| \*offset >= form.constant\)",
    )
    # A literal visits one row, leaves the offset map empty and has no pending child.
    update = change(update, "form.constant", "initial")
    update = change(update, "*value", "value")
    equal = one(
        term, r"fn levels_equal\(left: &Level, right: &Level\) -> bool \{\s*(.*?)\s*\}"
    )
    kinds = one(term, r"fn sorts_equal\(left: &Sort, right: &Sort\) -> bool \{(.*?)^\}")
    kinds = change(
        kinds, "(Sort::Type(left), Sort::Type(right))", "((false,left),(false,right))"
    )
    kinds = change(
        kinds, "(Sort::Strict(left), Sort::Strict(right))", "((true,left),(true,right))"
    )
    return (
        """
fn normal_form(value:u32)->(r:u64) ensures r==value as u64,{
    let initial:u64="""
        + init
        + "; let offset="
        + offset
        + "; "
        + update
        + """
}
fn levels_equal(left:u32,right:u32)->(r:bool) ensures r==(left==right),
{"""
        + equal
        + """}
fn sorts_equal(left:(bool,u32),right:(bool,u32))->(r:bool)
    ensures r==(left==right),
{"""
        + kinds
        + "}"
    )
