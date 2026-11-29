use semantic_vocabulary::{Proposition, ScalarTerm, ScalarType, ValueId};
use terminal_codec::contract_forms::{RepeatedClauses, clauses, conjunction, equal};

use crate::Result;

#[derive(Clone, Copy)]
pub(crate) enum Port {
    AndComm,
    AndAssoc,
    EqTrans,
}

pub(crate) struct Contract {
    pub subjects: Vec<(ValueId, ScalarType)>,
    pub premises: Vec<Proposition>,
    pub goal: Proposition,
    pub false_goal: Proposition,
}

impl Port {
    pub(crate) fn parse(id: &str) -> Result<Self> {
        match id {
            "Bool.and_comm" => Ok(Self::AndComm),
            "Bool.and_assoc" => Ok(Self::AndAssoc),
            "Eq.trans.Bool" => Ok(Self::EqTrans),
            _ => Err(format!("unknown theorem {id:?}").into()),
        }
    }

    pub(crate) fn name(self) -> &'static str {
        match self {
            Self::AndComm => "Bool.and_comm",
            Self::AndAssoc => "Bool.and_assoc",
            Self::EqTrans => "Eq.trans.Bool",
        }
    }

    pub(crate) fn negative(self) -> &'static str {
        match self {
            Self::AndComm | Self::AndAssoc => "the OR goal",
            Self::EqTrans => "the disequality goal",
        }
    }

    pub(crate) fn contract(self) -> Result<Contract> {
        let arity = match self {
            Self::AndComm => 2,
            Self::AndAssoc | Self::EqTrans => 3,
        };
        let subjects: Vec<_> = (1..=arity)
            .map(|i| (ValueId::new(i).unwrap(), ScalarType::Boolean))
            .collect();
        let values: Vec<_> = subjects
            .iter()
            .map(|&(id, ty)| ScalarTerm::value(id, ty))
            .collect();
        let (premises, goal, false_goal) = match self {
            Self::EqTrans => {
                let [x, y, z] = values.as_slice() else {
                    unreachable!()
                };
                let premises = clauses(
                    vec![equal(x.clone(), y.clone())?, equal(y.clone(), z.clone())?],
                    RepeatedClauses::Refuse,
                )?;
                let goal = equal(x.clone(), z.clone())?;
                let false_goal = implies(goal.clone(), Proposition::Falsehood);
                (premises, goal, false_goal)
            }
            Self::AndComm | Self::AndAssoc => {
                let mut inputs = Vec::new();
                for value in values {
                    inputs.push(equal(value, ScalarTerm::Boolean(true))?);
                }
                let and = |a, b| conjunction(vec![a, b]);
                let or = |a, b| {
                    clauses(vec![a, b], RepeatedClauses::Merge).map(Proposition::Disjunction)
                };
                let (left, right, changed) = match inputs.as_slice() {
                    [x, y] => (
                        and(x.clone(), y.clone())?,
                        and(y.clone(), x.clone())?,
                        or(y.clone(), x.clone())?,
                    ),
                    [x, y, z] => (
                        and(and(x.clone(), y.clone())?, z.clone())?,
                        and(x.clone(), and(y.clone(), z.clone())?)?,
                        and(x.clone(), or(y.clone(), z.clone())?)?,
                    ),
                    _ => unreachable!(),
                };
                (
                    vec![],
                    equivalent(left.clone(), right)?,
                    equivalent(left, changed)?,
                )
            }
        };
        Ok(Contract {
            subjects,
            premises,
            goal,
            false_goal,
        })
    }

    // Validate the actual saved formula without using the canonicalization
    // helpers used to construct the expected formula.
    pub(crate) fn retains_claim(
        self,
        subjects: &[(ValueId, ScalarType)],
        premises: &[Proposition],
        goal: &Proposition,
    ) -> bool {
        let vals: Vec<_> = subjects
            .iter()
            .map(|&(id, ty)| ScalarTerm::value(id, ty))
            .collect();
        match self {
            Self::EqTrans => {
                let [x, y, z] = vals.as_slice() else {
                    return false;
                };
                premises.len() == 2
                    && premises.iter().any(|p| equates(p, x, y))
                    && premises.iter().any(|p| equates(p, y, z))
                    && equates(goal, x, z)
            }
            Self::AndComm | Self::AndAssoc => {
                let Proposition::Implication {
                    premise,
                    conclusion,
                } = goal
                else {
                    return false;
                };
                let Proposition::Conjunction(parts) = premise.as_ref() else {
                    return false;
                };
                premises.is_empty()
                    && premise == conclusion
                    && parts.len() == vals.len()
                    && vals.iter().all(|v| {
                        parts
                            .iter()
                            .any(|p| equates(p, v, &ScalarTerm::Boolean(true)))
                    })
            }
        }
    }
}

fn equates(prop: &Proposition, lhs: &ScalarTerm, rhs: &ScalarTerm) -> bool {
    matches!(prop, Proposition::Equal(a,b) if (a == lhs && b == rhs) || (a == rhs && b == lhs))
}

fn implies(lhs: Proposition, rhs: Proposition) -> Proposition {
    Proposition::Implication {
        premise: Box::new(lhs),
        conclusion: Box::new(rhs),
    }
}

// Psi canonicalizes pure conjunctions. Swapping or regrouping them gives
// a reflexive implication that still names each of the universally bound inputs.
fn equivalent(left: Proposition, right: Proposition) -> Result<Proposition> {
    if left == right {
        return Ok(implies(left, right));
    }
    let both_true = conjunction(vec![left.clone(), right.clone()])?;
    let both_false = conjunction(vec![
        implies(left, Proposition::Falsehood),
        implies(right, Proposition::Falsehood),
    ])?;
    Ok(Proposition::Disjunction(clauses(
        vec![both_true, both_false],
        RepeatedClauses::Merge,
    )?))
}
