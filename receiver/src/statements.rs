use semantic_vocabulary::{IntegerSign, IntegerType, Proposition, ScalarTerm, ScalarType, ValueId};
use terminal_codec::contract_forms::{RepeatedClauses, clauses, conjunction, equal};

use crate::Result;

#[derive(Clone, Copy)]
pub(crate) enum Order {
    NonStrict,
    Strict,
}

#[derive(Clone, Copy)]
pub(crate) enum WordLaw {
    AndComm,
    OrComm,
    XorSelf,
    AndLeLeft,
    LeftLeOr,
}

#[derive(Clone, Copy)]
pub(crate) enum Port {
    Word(WordLaw, IntegerType),
    AndComm,
    AndAssoc,
    EqSymm,
    EqTrans,
    IntegerTransitivity { order: Order, ty: IntegerType },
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
            "Eq.symm.Bool" => Ok(Self::EqSymm),
            "Eq.trans.Bool" => Ok(Self::EqTrans),
            _ => {
                let unknown = || format!("unknown theorem {id:?}");
                let (carrier, theorem) = id.split_once('.').ok_or_else(unknown)?;
                let (sign, width) = match carrier {
                    "UInt8" => (IntegerSign::Unsigned, 8),
                    "UInt16" => (IntegerSign::Unsigned, 16),
                    "UInt32" => (IntegerSign::Unsigned, 32),
                    "UInt64" => (IntegerSign::Unsigned, 64),
                    "Int8" => (IntegerSign::Signed, 8),
                    "Int16" => (IntegerSign::Signed, 16),
                    "Int32" => (IntegerSign::Signed, 32),
                    "Int64" => (IntegerSign::Signed, 64),
                    _ => return Err(unknown().into()),
                };
                let ty = IntegerType::new(sign, width)?;
                Ok(match theorem {
                    "and_comm" => Self::Word(WordLaw::AndComm, ty),
                    "or_comm" => Self::Word(WordLaw::OrComm, ty),
                    "xor_self" => Self::Word(WordLaw::XorSelf, ty),
                    "and_le_left" if sign == IntegerSign::Unsigned => {
                        Self::Word(WordLaw::AndLeLeft, ty)
                    }
                    "left_le_or" if sign == IntegerSign::Unsigned => {
                        Self::Word(WordLaw::LeftLeOr, ty)
                    }
                    "lt_trans" => Self::IntegerTransitivity {
                        order: Order::Strict,
                        ty,
                    },
                    "le_trans" => Self::IntegerTransitivity {
                        order: Order::NonStrict,
                        ty,
                    },
                    _ => return Err(unknown().into()),
                })
            }
        }
    }

    pub(crate) fn negative(self) -> &'static str {
        match self {
            Self::Word(WordLaw::AndComm | WordLaw::OrComm, _) => "a change to the right operand",
            Self::Word(WordLaw::XorSelf, _) => "the negation of the XOR identity",
            Self::Word(WordLaw::AndLeLeft | WordLaw::LeftLeOr, _) => {
                "the reversed bitwise bound"
            }
            Self::AndComm | Self::AndAssoc => "the OR goal",
            Self::EqSymm | Self::EqTrans => "the disequality goal",
            Self::IntegerTransitivity { .. } => "the reversed-order goal",
        }
    }

    pub(crate) fn contract(self) -> Result<Contract> {
        let arity = match self {
            Self::Word(WordLaw::XorSelf, _) => 1,
            Self::AndComm | Self::EqSymm | Self::Word(_, _) => 2,
            Self::AndAssoc | Self::EqTrans | Self::IntegerTransitivity { .. } => 3,
        };
        let ty = match self {
            Self::IntegerTransitivity { ty, .. } | Self::Word(_, ty) => ScalarType::Integer(ty),
            _ => ScalarType::Boolean,
        };
        let subjects: Vec<_> = (1..=arity)
            .map(|i| (ValueId::new(i).unwrap(), ty))
            .collect();
        let values: Vec<_> = subjects
            .iter()
            .map(|&(id, ty)| ScalarTerm::value(id, ty))
            .collect();
        let (premises, goal, false_goal) = match self {
            Self::Word(WordLaw::AndComm | WordLaw::OrComm, ty) => {
                let x = values[0].clone();
                let y = values[1].clone();
                let op = if matches!(self, Self::Word(WordLaw::AndComm, _)) {
                    ScalarTerm::integer_bitwise_and
                } else {
                    ScalarTerm::integer_bitwise_or
                };
                let lhs = op(ty, x.clone(), y.clone())?;
                (
                    vec![],
                    equal(lhs.clone(), op(ty, y, x.clone())?)?,
                    equal(lhs, x)?,
                )
            }
            Self::Word(law @ (WordLaw::AndLeLeft | WordLaw::LeftLeOr), ty) => {
                let x = values[0].clone();
                let y = values[1].clone();
                let (left, right) = match law {
                    WordLaw::AndLeLeft => (ScalarTerm::integer_bitwise_and(ty, x.clone(), y)?, x),
                    _ => (x.clone(), ScalarTerm::integer_bitwise_or(ty, x, y)?),
                };
                (
                    vec![],
                    Proposition::LessOrEqual(left.clone(), right.clone()),
                    Proposition::LessOrEqual(right, left),
                )
            }
            Self::Word(WordLaw::XorSelf, ty) => {
                let x = values[0].clone();
                let lhs = ScalarTerm::integer_bitwise_xor(ty, x.clone(), x)?;
                let goal = equal(lhs, ScalarTerm::integer(ty, ty.zero())?)?;
                (vec![], goal.clone(), implies(goal, Proposition::Falsehood))
            }
            Self::IntegerTransitivity { order, .. } => {
                let [x, y, z] = values.as_slice() else {
                    unreachable!()
                };
                let compare = |a: &ScalarTerm, b: &ScalarTerm| match order {
                    Order::NonStrict => Proposition::LessOrEqual(a.clone(), b.clone()),
                    Order::Strict => Proposition::LessThan(a.clone(), b.clone()),
                };
                (
                    clauses(vec![compare(x, y), compare(y, z)], RepeatedClauses::Refuse)?,
                    compare(x, z),
                    compare(z, x),
                )
            }
            Self::EqSymm => {
                let [x, y] = values.as_slice() else {
                    unreachable!()
                };
                let premise = equal(x.clone(), y.clone())?;
                let goal = equal(y.clone(), x.clone())?;
                let false_goal = implies(goal.clone(), Proposition::Falsehood);
                (vec![premise], goal, false_goal)
            }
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
            Self::Word(_, _) => self
                .contract()
                .is_ok_and(|c| c.subjects == subjects && c.premises == premises && c.goal == *goal),
            Self::IntegerTransitivity { order, .. } => {
                let [x, y, z] = vals.as_slice() else {
                    return false;
                };
                let compares = |p: &Proposition, x: &ScalarTerm, y: &ScalarTerm| match (order, p) {
                    (Order::NonStrict, Proposition::LessOrEqual(a, b))
                    | (Order::Strict, Proposition::LessThan(a, b)) => a == x && b == y,
                    _ => false,
                };
                premises.len() == 2
                    && premises.iter().any(|p| compares(p, x, y))
                    && premises.iter().any(|p| compares(p, y, z))
                    && compares(goal, x, z)
            }
            Self::EqSymm => {
                let ([x, y], [premise]) = (vals.as_slice(), premises) else {
                    return false;
                };
                equates(premise, x, y) && equates(goal, y, x)
            }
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
