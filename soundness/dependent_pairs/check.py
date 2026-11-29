"""Check dependent pairs and project the pair continuations from the pinned Rust checker."""
import argparse
import os
import re
import subprocess
from pathlib import Path

from soundness.closure.check_rust import compact, exact, unique
from soundness.formation_levels.check import source
from verify import LEAN_COMMIT

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def project(typing):
    t = compact(typing)
    tokens = {}

    def capture(pattern, names):
        # All material between capture sites is part of the reviewed arm.
        # Only the operand selections are substituted into the Lean program.
        matches = re.findall(pattern, t)
        if len(matches) != 1:
            raise ValueError(f"Review the Rust pair branch with operands {names}")
        result = matches[0]
        return [names[key] for key in (result if isinstance(result, tuple) else (result,))]

    positions = [t.index(pattern) for pattern in (
        "(Term::Pair{first:lf,second:ls,},Term::Pair{first:rf,second:rs,},)",
        "(Term::Pair{first,second},_)", "(_,Term::Pair{first,second})",
    )]
    if positions[0] >= min(positions[1:]):
        raise ValueError("The written pair comparison must precede both one-sided eta arms")
    pair = r"Term::Pair\{first:lf,second:ls,\},Term::Pair\{first:rf,second:rs,\},"
    head = r"letty=head\(arena,context,shared_type,budget,retained\)\?;matcharena.get\(ty\)\{"
    sigma = r"Term::Sigma\{domain,codomain\}=>"
    end = r"_=>Step::Complete\(false\),\}\}"
    compare = r"compare\(terms\((\w+),(\w+)\).at\(domain,retained\),Some\(Work::PairFirst\{"
    tokens["BOTH"] = ",".join(capture(
        r"\(" + pair + r"\)=>\{" + head + sigma + compare +
        r"left:Second::Stored\((\w+)\),right:Second::Stored\((\w+)\),codomain,substitution:(\w+),retained,\}\),\)," + end,
        {x: x for x in ("lf", "ls", "rf", "rs")}))
    for left, side in ((True, "LEFT"), (False, "RIGHT")):
        pattern = "Term::Pair{first,second},_" if left else "_,Term::Pair{first,second}"
        other = "right" if left else "left"
        names = {"first": "f", "second": "s", other: "r" if left else "l",
                 "other_first": ".fst r" if left else ".fst l"}
        stored = r"Second::Stored\((\w+)\)"
        projected = r"Second::Project\((\w+)\)"
        operands = capture(
            re.escape("(" + pattern + ")=>{") + head + sigma +
            re.escape("{letother_first=arena.insert(Term::Fst{pair:" + other + "});") + compare +
            "left:" + (stored if left else projected) + ",right:" + (projected if left else stored) +
            r",codomain,substitution:(\w+),retained,\}\),\)\}" + end, names)
        position = 3 if left else 2
        operands[position] = ".snd " + operands[position]
        tokens[side] = ",".join(operands)
    equal = unique(t, r"Self::PairFirst\{left,right,codomain,substitution,retained,\}=>\{if(!?)value.require_converted\(\)\{returnOk\(Step::Complete\(false\)\);\}"
                   r"letleft=left.resolve\(arena\);letright=right.resolve\(arena\);letsecond_type=substitute\(arena,codomain,substitution\);"
                   r"compare\(Terms\{left,right\}.at\(second_type,retained\),None\)\}")
    tokens["GUARD"] = "agreed" if equal == "!" else "!agreed"
    exact(typing, "Self::Stored(value) => value, Self::Project(pair) => arena.insert(Term::Snd { pair }),")
    exact(typing, "(Term::Fst { pair: left }, Term::Fst { pair: right }) | (Term::Snd { pair: left }, Term::Snd { pair: right }) => infer(left, Work::ProjectionType { pairs: Terms { left, right }, retained, },),")
    exact(typing, "Self::ProjectionType { pairs, retained } => { let inferred = head(arena, context, value.require_inferred(), budget, retained)?; match arena.get(inferred) { Term::Sigma { .. } => compare(pairs.at(inferred, retained), None), _ => Step::Complete(false), } }")
    exact(typing, """if let Term::Pair { first, second } = arena.get(term) {
      let head = weak_head_normalize(arena, context.signature(), expected, budget)?;
      if let Term::Sigma { domain, codomain } = arena.get(head) {
        pending.push(Pending::CheckPairSecond { first, second, codomain, prefix: context.bindings.len(), });
        current = Operation::CheckFormed { term: first, expected: domain, sort: None, }; continue;
      } }""")
    tokens["CHECK_INDEX"], = capture(r"Some\(Pending::CheckPairSecond\{first,second,codomain,prefix,\}\)=>\{value.require_checked\(\);context.bindings.truncate\(prefix\);"
        r"current=Operation::CheckFormed\{term:second,expected:substitute\(arena,codomain,(\w+)\),sort:None,\};break;\}", {"first": "x", "second": "y"})
    for arm, value in (("Fst", "true"), ("Snd", "false")):
        exact(typing, "Term::" + arm + " { pair } => { pending.push(Pending::Projection { is_first: " + value +
              ", pair, }); current = Operation::Infer(pair); continue; }")
    first, selected = capture(r"Pending::Projection\{is_first,pair\}=>\{lethead=weak_head_normalize\(arena,context.signature\(\),inferred,budget,\)\?;"
        r"letTerm::Sigma\{domain,codomain\}=arena.get\(head\)else\{returnErr\(CoreError::NotAPair\{pair,actual_type:head,\}\);\};"
        r"inferred=ifis_first\{(\w+)\}else\{letprojected=arena.insert\(Term::Fst\{pair\}\);substitute\(arena,codomain,(\w+)\)\};\}",
        {"domain": "A", "pair": "p", "projected": "(.fst p)"})
    tokens.update(PROJECT_FIRST=first, PROJECT_SECOND="B.atArg " + selected)
    template = (HERE / "PairDispatch.lean.in").read_text(encoding="utf8")
    if set(re.findall(r"@@(\w+)@@", template)) != set(tokens):
        raise ValueError("Review the pair projection parameters")
    return re.sub(r"@@(\w+)@@", lambda m: tokens[m[1]], template)

REPORTS = {
    "PairInterpretation": ("Omega.Consistency.Pairs.", "*formation formation_kind +strict_fields +projections +components +extensional +eta"),
    "PairSyntax": ("", ""),
    "PairRules": ("Omega.DependentPairs.", "*fundamental *no_closed_witness"),
    "PairEmbedding": ("Omega.DependentPairs.Embedding.", "recover +of_core"),
    "PairDispatch": ("Omega.DependentPairs.Dispatch.", "exact_schedule successful_children inferred_projection checked_pair +pair_sound *Trace.sound *complete_pair"),
    "PairExamples": ("Omega.DependentPairs.Examples.", "mixed_values *mixed_distinguishes strict_pairs dependent_eta dependent_frames"),
}


def check(lean, compiler, out, module_dirs):
    if LEAN_COMMIT not in subprocess.check_output([lean, "--version"], text=True):
        raise ValueError(f"Expected Lean commit {LEAN_COMMIT}")
    _, typing = source(compiler)
    out = Path(out).resolve()
    out.mkdir(parents=True, exist_ok=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join(str(Path(p).resolve()) for p in [out, *module_dirs]))

    def run(name, body):
        file = out / (name + ".lean")
        file.write_text(body, encoding="utf8")
        p = subprocess.run([lean, "-DwarningAsError=true", "-o", name + ".olean", file.name],
                           cwd=out, env=env, capture_output=True, encoding="utf8")
        log = p.stdout + p.stderr
        (out / (name + ".log")).write_text(log, encoding="utf8")
        return p.returncode, log

    for name, (namespace, theorems) in REPORTS.items():
        body = project(typing) if name == "PairDispatch" else (HERE / (name + ".lean")).read_text(encoding="utf8")
        exit_code, log = run(name, body)
        expected = []
        for theorem in theorems.split():
            axioms = "propext, Classical.choice, Quot.sound" if theorem.startswith("*") else "propext, Quot.sound" if theorem.startswith("+") else "propext"
            expected.append(f"'{namespace}{theorem.lstrip('*+')}' depends on axioms: [{axioms}]")
        if exit_code or " ".join(log.split()) != " ".join(" ".join(expected).split()):
            raise RuntimeError(f"{name} failed its theorem check:\n{log}")

    # Alter Rust operands before projection. Fail at the theorem which distinguishes the change.
    for name, arm, old, new, theorem in (
        ("ReuseLeftSecond", "left: Second::Stored(ls)", "right: Second::Stored(rs)", "right: Second::Stored(ls)", "exact_schedule"),
        ("UseWrittenEtaIndex", "left: Second::Stored(second)", "substitution: other_first", "substitution: first", "exact_schedule"),
        ("DropFirstRefusal", "Self::PairFirst {", "if !value.require_converted()", "if value.require_converted()", "successful_children"),
        ("PutSecondInFamily", "Some(Pending::CheckPairSecond {", "expected: substitute(arena, codomain, first)", "expected: substitute(arena, codomain, second)", "checked_pair"),
        ("PutPairInFamily", "Pending::Projection { is_first, pair } =>", "substitute(arena, codomain, projected)", "substitute(arena, codomain, pair)", "inferred_projection"),
    ):
        # The comparison helper and the pending driver each have other branches.
        # Match the mutation only within its owning branch.
        if typing.count(arm) != 1:
            raise ValueError(f"Review the Rust pair branch for {name}")
        start = typing.index(arm)
        offset = typing.index(old, start)
        altered = typing[:offset] + new + typing[offset + len(old):]
        exit_code, log = run(name, project(altered))
        target = "Omega.DependentPairs.Dispatch." + theorem
        if not exit_code or not re.search(r"'" + re.escape(target) + r"' depends on axioms: \[[^\]]*\bsorryAx\b", log):
            raise RuntimeError(f"{name} did not invalidate {target}:\n{log}")
    print("Verified dependent pair formation, both projections, comparison frames, both eta directions and closed consistency. "
          "Five Rust mutations failed their named theorems.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", default=os.environ.get("LEAN", "lean"))
    parser.add_argument("--compiler", type=Path, default=ROOT / ".omega")
    parser.add_argument("--out", type=Path, default=ROOT / ".out" / "dependent-pairs")
    parser.add_argument("--module-path", action="append", type=Path, required=True)
    args = parser.parse_args()
    check(args.lean, args.compiler, args.out, args.module_path)
