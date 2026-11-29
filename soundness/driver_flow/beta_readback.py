"""Translate the Verus physical row relation used by the successful beta call."""

from pathlib import Path

from soundness.ground.product_frames import exact

HERE = Path(__file__).resolve().parent


def module():
    source = (HERE.parent / "arena_tree" / "ordinary_readback.rs.in").read_text(encoding="utf8")
    definition = source.split("spec fn follows(", 1)[1].split("\n}", 1)[0]
    text = "".join(definition.split())
    prefix = ("a:&Arena,h:Handle,x:Raw)->booldecreasesx{ifread(a,h).is_none(){false}else{"
              "match(project(&read(a,h).unwrap()),x){")
    if not text.startswith(prefix):
        raise ValueError("Review ordinary readback at a physical handle")
    text = text[len(prefix):]
    branches = []
    for term, raw, tree in (("variable", "Variable", "var"), ("constant", "Constant", "const"), ("sort", "Universe", "univ")):
        part = f"(Some(PhysicalRow::{raw}(i)),Raw::{raw}(j))=>i==j,"
        if not text.startswith(part):
            raise ValueError(f"Review the physical {raw} readback equation")
        text = text[len(part):]
        branches.append(f"  | .{tree} j => match read h with | some (.{term} i) => i == j | _ => false")
    for term, raw, tree in (("pi", "Pi", "pi"), ("lambda", "Lambda", "lam"), ("apply", "Apply", "app")):
        part = f"(Some(PhysicalRow::{raw}(u,v)),Raw::{raw}(x,y))"
        if not text.startswith(part):
            raise ValueError(f"Review ordered {raw} children")
        text = text[len(part):].removeprefix("|")
        branches.append(f"  | .{tree} x y => match read h with | some (.{term} u v) => follows read u x && follows read v y | _ => false")
    if text != "=>follows(a,u,*x)&&follows(a,v,*y),_=>false,}}":
        raise ValueError("Review recursive physical operand order")
    physical = (HERE / "application_substitution.rs.in").read_text(encoding="utf8")
    step = physical.split("fn beta_substitute(", 1)[1]
    exact(step, """read(&old(s).terms,parent) matches Some(Term::Apply{argument,..}) && follows(&old(s).terms,argument,x),
                   read(&old(s).terms,focus) matches Some(Term::Lambda{body,..}) && follows(&old(s).terms,body,b),""")
    exact(step, """ensures final(s).terms.keeps(&old(s).terms), r matches Ok(h) ==> known(&final(s).terms,h)
        && keeps_ordinary(&old(s).terms,&final(s).terms) && fits(b,Action::Replace(x),0)
        && follows(&final(s).terms,h,map_raw(b,Action::Replace(x),0))""")
    return (HERE.parent / "inference_cache" / "BetaReadback.lean.in").read_text(encoding="utf8").replace(
        "@@FOLLOWS@@", "\n".join(branches))



def check(run):
    source = module()
    status, log = run("BetaReadback", source)
    if status or "sorryAx" in log:
        raise RuntimeError(log)
    for name in ("follows_iff", "physical_replace", "at_session", "replay_reads", "primitives"):
        expected = f"'Omega.Strengthening.Runtime.BetaReadback.{name}' depends on axioms: [propext, Classical.choice, Quot.sound]"
        if expected not in log.splitlines():
            raise ValueError(log)
