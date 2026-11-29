"""Carry the stored free-variable bound and universe-parameter flag from parsing into substitution."""

from pathlib import Path

from soundness.application.check import change

HERE = Path(__file__).parent


def post(s, name, predicate):
    start = s.index(name)
    pos = s.index("ensures ", start) + len("ensures ")
    return s[:pos] + predicate + ",\n        " + s[pos:]


def attach(code):
    code = post(
        code,
        "fn insert_with_summaries(",
        "variable_bounds(old(self)) && full_bound(old(self),&term,required) && parameter_summary(old(self),&term,has_level_params) ==> variable_bounds(final(self))",
    )
    i = code.index("fn insert_with_summaries(")
    j = code.index("        handle\n", i)
    code = (
        code[:j]
        + """        proof {if variable_bounds(&before) && full_bound(&before,&term,required) && parameter_summary(&before,&term,has_level_params) {
            bounds_after_insert(&before,self,handle,term,required,has_level_params);
        }}
"""
        + code[j:]
    )
    code = post(
        code,
        "fn represented_insert(",
        "variable_bounds(old(self)) && full_bound(old(self),&r,required) && parameter_summary(old(self),&r,flag) ==> variable_bounds(final(self))",
    )
    code = change(
        code,
        "fn row_bound(&self,row:&Term)->Option<u32> {",
        "fn row_bound(&self,row:&Term)->(r:Option<u32>) ensures full_bound(self,row,r), right_bound(row,r) {\n        proof {reveal(edges);}",
    )
    start = code.index("fn row_bound(&self")
    stop = code.index("fn row_parameters(", start)
    body = change(
        code[start:stop],
        "for i in 0..children.len() {",
        "for i in iter:0..children.len() invariant bounded_children(self,children@,i as int,required), {",
    )
    body = change(
        body,
        "            required=required.max(self.required_bindings(child)?.saturating_sub(binders));",
        """            let previous=required;
            let child_bound=self.required_bindings(child)?;
            required=previous.max(child_bound.saturating_sub(binders));
            assert forall|j:int|0<=j<=i implies {
                let (h,b)=#[trigger] children@[j];self.entry(h) matches Some(s) && s.1 as int<=required as int+b
            } by {if j<i {assert(bounded_children(self,children@,i as int,previous));}}""",
    )
    code = code[:start] + body + code[stop:]
    start = code.index("fn row_parameters(")
    stop = code.index("Some(has)", start)
    body = code[start:stop]
    body = change(
        body,
        "->Option<bool> {",
        "->(r:Option<bool>) ensures parameter_summary(self,row,r) { proof {reveal(edges);}",
    )
    body = change(
        body,
        "for i in 0..levels.len() {",
        "for i in 0..levels.len() invariant forall|j:int|0<=j<i ==> scoped(&#[trigger] levels@[j],0), {",
    )
    body = change(
        body,
        "for i in 0..children.len() {",
        "for i in 0..children.len() invariant has==false ==> parameter_children(self,children@,i as int), {",
    )
    body = change(
        body,
        "has=has || self.has_level_params(child)?;",
        """has=has || self.has_level_params(child)?;
        assert forall|j:int|0<=j<=i && has==false implies (self.entry((#[trigger] children@[j]).0) matches Some(x) && !x.2) by {
            if j<i {assert(parameter_children(self,children@,i as int));}
        }""",
    )
    code = code[:start] + body + code[stop:]
    code = post(
        code,
        "fn share_row(",
        "variable_bounds(old(self)) ==> variable_bounds(final(self))",
    )
    code = post(
        code, "fn intern_row(", "variable_bounds(old(a)) ==> variable_bounds(final(a))"
    )
    code = post(
        code,
        "fn concrete_canonicalize(",
        "result.is_ok() && variable_bounds(old(a)) ==> variable_bounds(final(a))",
    )
    i = code.index(
        "for pos in iter: 0..order.len()", code.index("fn concrete_canonicalize(")
    )
    j = code.index("invariant ", i) + len("invariant ")
    code = (
        code[:j]
        + "variable_bounds(old(a)) ==> variable_bounds(a),\n            "
        + code[j:]
    )
    code = post(
        code,
        "fn concrete_certificate(",
        "r.is_ok() && variable_bounds(old(a)) ==> variable_bounds(final(a))",
    )
    code = post(code, "fn decoded_empty(", "variable_bounds(&r)")
    code = post(
        code, "fn decode_rows(", "r matches Ok(pair) ==> variable_bounds(&pair.0)"
    )
    i = code.index("for i in iter:0..node_count", code.index("fn decode_rows("))
    j = code.index("invariant", i, code.index("fn decoded_root(", i)) + len("invariant")
    code = code[:j] + " variable_bounds(&arena),\n            " + code[j:]
    code = post(
        code,
        "fn parse_certificate(",
        "r matches Ok(pair) ==> variable_bounds(&pair.0.arena)",
    )
    # The same function proves the raw byte layout and the variable invariant.
    # Give their combined verification query the budget used by the domain proofs.
    if "#[verifier::rlimit(40)]\nfn parse_certificate(" not in code:
        code = change(
            code,
            "fn parse_certificate(",
            "#[verifier::rlimit(25)]\nfn parse_certificate(",
        )
    code = change(
        code,
        "    a.terms.valid_metadata() && fields_in(c,syntax_set(&a.terms)) && a.terms.items.len()<=u32::MAX",
        "    variable_bounds(a) && a.terms.valid_metadata() && fields_in(c,syntax_set(&a.terms)) && a.terms.items.len()<=u32::MAX",
    )
    code = post(
        code,
        "fn store(s:&mut Storage,origin:Ghost<Origin>,row:Atom)",
        "super::variable_bounds(old(s)) ==> super::variable_bounds(final(s))",
    )
    code = post(
        code,
        "pub(super) fn allocate_value(",
        "super::variable_bounds(old(s)) ==> super::variable_bounds(final(s))",
    )
    return (
        code
        + "\nverus! {\n"
        + (HERE.parent / "arena/parameter_flags.rs.in").read_text(encoding="utf8")
        + (HERE / "variable_bounds.rs.in").read_text(encoding="utf8")
        + "\n}\n"
    )
