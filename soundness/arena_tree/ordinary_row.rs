enum PhysicalRow {
    Variable(u32),
    Constant(u32),
    Universe(u32),
    Pi(TermHandle, TermHandle),
    Lambda(TermHandle, TermHandle),
    Apply(TermHandle, TermHandle),
}

fn ordinary_row(term: &Term) -> Option<PhysicalRow> {
    match term {
        Term::Variable(i) => Some(PhysicalRow::Variable(*i)),
        Term::Constant {
            declaration,
            levels,
        } if levels.is_empty() => Some(PhysicalRow::Constant(*declaration)),
        Term::Sort(Sort::Type(Level::Constant(n))) => Some(PhysicalRow::Universe(*n)),
        Term::Pi { domain, codomain } => Some(PhysicalRow::Pi(*domain, *codomain)),
        Term::Lambda { domain, body } => Some(PhysicalRow::Lambda(*domain, *body)),
        Term::Apply { function, argument } => Some(PhysicalRow::Apply(*function, *argument)),
        _ => None,
    }
}
