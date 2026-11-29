use mathematical_kernel::{Level, Sort, sorts_equal};
use std::{env, fs};

fn parse_level(expression: &str) -> Result<Level, String> {
    let mut stack = Vec::new();
    for token in expression.split_whitespace() {
        let level = match token {
            "s" => Level::Successor(Box::new(stack.pop().ok_or("missing successor operand")?)),
            "m" => {
                let right = stack.pop().ok_or("missing maximum operand")?;
                let left = stack.pop().ok_or("missing maximum operand")?;
                Level::Maximum(Box::new(left), Box::new(right))
            }
            _ => {
                let (tag, number) = token.split_at_checked(1).ok_or("invalid level token")?;
                let value = number.parse::<u32>().map_err(|err| err.to_string())?;
                match tag {
                    "c" => Level::Constant(value),
                    "p" => Level::Parameter(value),
                    _ => return Err(format!("unexpected level token {token}")),
                }
            }
        };
        stack.push(level);
    }
    if stack.len() != 1 {
        return Err(format!("malformed level expression {expression}"));
    }
    Ok(stack.pop().unwrap())
}

fn main() -> Result<(), String> {
    let path = env::args()
        .nth(1)
        .ok_or("supply the Lean comparison matrix")?;
    let file = fs::read_to_string(path).map_err(|err| err.to_string())?;
    let mut rows = Vec::new();
    for line in file.lines() {
        let (expression, expected) = line.split_once('\t').ok_or("missing comparison row")?;
        rows.push((Sort::Type(parse_level(expression)?), expected));
    }
    if rows.is_empty() {
        return Err("empty comparison matrix".into());
    }
    let mut equal = 0;
    for (i, (left, expected)) in rows.iter().enumerate() {
        if expected.len() != rows.len() {
            return Err(format!("wrong row width at {i}"));
        }
        for (j, (right, _)) in rows.iter().enumerate() {
            let bit = match expected.as_bytes()[j] {
                b'0' => false,
                b'1' => true,
                _ => return Err(format!("invalid bit at {i},{j}")),
            };
            if sorts_equal(left, right) != bit {
                return Err(format!(
                    "kernel disagrees with Lean at {i},{j}: {left:?}, {right:?}"
                ));
            }
            equal += usize::from(bit);
        }
    }
    println!(
        "{} levels, {} ordered comparisons, {equal} equal",
        rows.len(),
        rows.len().pow(2)
    );
    Ok(())
}
