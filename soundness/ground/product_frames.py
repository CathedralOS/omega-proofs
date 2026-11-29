"""Retain the dispatch and both continuation bodies from the pinned typing driver."""

from soundness.application.check import change, one
from soundness.ground.declarations import compact
from soundness.ground.driver import matching


def function_block(text, start):
    pos = text.index(start) + len(start)
    return text[pos : matching(text, pos - 1) - 1]


def frames(typing, term):
    dispatch = one(
        typing,
        r"Operation::Infer\(term\) => JudgmentValue::Inferred\(match arena.get\(term\) \{\s*(Term::Pi .*?)\s*Term::Squash \{ ty \} =>",
    )

    def schedule(kind):
        body = function_block(dispatch, "Term::" + kind + " { domain, codomain } => {")
        return change(
            change(body, "Operation::Infer(domain)", "domain"), "continue;", ""
        )

    domain, read, finish = one(
        typing,
        r"Some\(frame\) => \{\s*let mut inferred = value.require_inferred\(\);\s*match frame \{\s*"
        r"Pending::FormationDomain \{\s*formation,\s*domain,\s*codomain,\s*\} => \{(.*?)break;\s*\}\s*"
        r"Pending::FormationCodomain \{\s*formation,\s*codomain,\s*domain_sort,\s*prefix,\s*\} => \{\s*"
        r"(let codomain_sort =\s*.*?;)(.*?)\}\s*Pending::Layer",
    )
    domain = change(
        domain,
        "inferred_sort(arena, &context, domain, inferred, budget)?",
        "read_sort(inferred)?",
    )
    domain = domain.replace("context.bindings", "bindings")
    domain = change(domain, "bindings.push(domain);", "bindings.push(domain.identity);")
    domain = change(domain, "Operation::Infer(codomain)", "codomain")
    read = change(
        read,
        "inferred_sort(arena, &context, codomain, inferred, budget)?",
        "read_sort(inferred)?",
    )
    finish = change(
        finish, "context.bindings.truncate(prefix)", "bindings.truncate(prefix)"
    )
    constant = one(
        term,
        r"\(Level::Constant\(left\), Level::Constant\(right\)\) => Level::Constant\((.*?)\),",
    )
    finish = change(
        finish,
        "domain_sort.level().maximum(codomain_sort.level())",
        constant.replace("left", "domain_sort.level()").replace(
            "right", "codomain_sort.level()"
        ),
    )
    finish = change(
        finish,
        "inferred = arena.insert(Term::Sort(sort));",
        "let result=store(s,o,sort.as_row());",
    )
    return (
        """
    let current;
    if p.shape.sigma {"""
        + schedule("Sigma")
        + """} else {"""
        + schedule("Pi")
        + """}
    let inferred=child(s,o,current,bindings.as_slice(),cache,pending)?;
    let Some(Pending::FormationDomain{formation,domain,codomain})=pending.pop() else {unreachable!()};
    let current;
    """
        + domain
        + """
    let ghost after_domain=world(s,o@);
    assert(bindings@ =~= seq![p.domain]);
    let result=child(s,o,current,bindings.as_slice(),cache,pending);
    proof {transitive(before,after_domain,world(s,o@));}
    let inferred=result?;
    let Some(Pending::FormationCodomain{formation,codomain,domain_sort,prefix})=pending.pop() else {unreachable!()};
    """
        + read
        + """
    let ghost after_children=world(s,o@);
    """
        + finish
        + """
    proof {
        retain(after_children,world(s,o@),Seq::empty(),cache);
        transitive(before,after_children,world(s,o@));
        assert(super::product_premises(p.shape,domain_sort.value(),codomain_sort.value()));
    }
    result
"""
    )


def exact(source, fragment):
    if compact(source).count(compact(fragment)) != 1:
        raise ValueError("Review the source projection: " + fragment)


def audit_children(typing, substitution):
    # The shared outer loop already checks the Infer lookup/remember protocol.
    # Its two inlined requests use the same mutable map and a cloned context.
    for fragment in (
        "Term::Variable(index) => context.lookup(arena,index).ok_or(CoreError::UnboundVariable { index,context_depth:context.len(),}),",
        "let distance=index.checked_add(1)?; let position=depth.checked_sub(usize::try_from(distance).ok()?)?; Some((position,distance))",
        "let (position,distance)=binding_position(self.bindings.len(),index)?; let stored=self.bindings[position]; Some(shift(arena,stored,0,distance))",
        """let bindings=&context.bindings[self.initial_bindings..]; let mut common=0;
        while common<self.active_bindings.len() && common<bindings.len() && self.active_bindings[common].0==bindings[common] {common+=1;}
        self.active_bindings.truncate(common);
        let mut scope=self.active_bindings.last().map_or(InferenceScope(0),|&(_,scope)|scope);
        for &binding in &bindings[common..] {let next=InferenceScope(self.scopes.len()+1);
        scope=*self.scopes.entry((scope,binding)).or_insert(next);self.active_bindings.push((binding,scope));} scope""",
        "Some(Pending::RememberInference {scope,term})=>{ let ty=value.require_inferred(); inferred_types.types.insert((scope,term),ty);",
    ):
        exact(typing, fragment)
    for fragment in (
        """if amount==0 {return term;} remap(arena,term,cutoff,Remapping::Shift{amount})
            .expect("a term shift has no universe parameters to refuse")""",
        "Self::Shift{..}|Self::Substitute{..}=>arena.required_bindings(term).is_some_and(|required|required<=scope),",
        "if operation.preserves(arena,root,scope) {return Ok(root);}",
        "let slots=arena.node(term).subterms();if slots.is_empty() {let result=operation.leaf(arena,term,scope)?;",
        "_=>Ok(term),",
    ):
        exact(substitution, fragment)
