"""Join the physical scheduler steps to the control routes extracted from the same Rust MIR."""

import json

from soundness.arena_tree import cache_journal as journal
from soundness.driver_flow import certify

DELIVERED = {"inferred","checked","converted"}


def control(before, after):
    """The scheduler pops one frame for a delivery. Every older frame retains its operands."""
    if before.point.tag in DELIVERED:
        if not before.frames:
            raise ValueError("scheduler stepped past a terminal delivery")
        source, retained = before.frames[0].tag, before.frames[1:]
    else:
        source, retained = "op." + before.point.tag, before.frames
    pushed = len(after.frames) - len(retained)
    if pushed < 0 or after.frames[pushed:] != retained:
        raise ValueError("scheduler changed a retained frame")
    names = tuple(f.tag for f in reversed(after.frames[:pushed]))
    if after.point.tag in DELIVERED:
        return source, names, "deliver", after.point.tag.capitalize()
    return source, names, "run", after.point.tag


def key(text):
    return journal.lean_key(journal.handle(text))


def lean_list(items):
    return "[" + ",".join(items) + "]"


def frame(f):
    if f.tag not in certify.FRAMES:
        raise ValueError(f"unreviewed compiled stack frame: {f.tag}")
    prefix = "none" if f.prefix is None else f"(some {f.prefix})"
    args = lean_list(json.dumps(x) for x in f.args)
    memo = "none"
    if f.tag == "RememberInference":
        scope, term = f.args
        memo = f"(some ({journal.number(scope)},{key(term)}))"
    return f"⟨{json.dumps(f.tag)},{prefix},{args},{memo}⟩"


def action(s):
    tag, args = s.point.tag, s.point.args
    if tag == "Infer":
        term, = args
        if type(s.closed) is not bool or type(s.scope) is not int:
            raise ValueError("unobserved cache selection for Infer")
        return f".infer {key(term)} {str(s.closed).lower()} {s.scope}"
    if tag == "CheckFormed":
        term, goal, sort = args
        return f".formed {key(term)} {key(goal)} {json.dumps(sort)}"
    if tag == "converted":
        verdict, = args
        if verdict not in ("true","false"):
            raise ValueError("invalid returned comparison")
        return ".converted " + verdict
    modes = {"Check":("check",2), "Convert":("convert",3), "CheckConversion":("checkConversion",3),
             "inferred":("inferred",1), "checked":("checked",0)}
    if tag not in modes or len(args) != modes[tag][1]:
        raise ValueError(f"unreviewed physical operation or return: {s.point}")
    return " ".join(["."+modes[tag][0], *map(key,args)])


def sample(s):
    return "⟨" + ",".join((action(s),lean_list(map(frame,s.frames)),
                           lean_list(map(journal.lean_key,s.bindings)))) + "⟩"


def render(runs, pairs):
    alternatives = {}
    for index, (row, _) in enumerate(pairs):
        alternatives.setdefault(row, []).append(index)
    texts = []
    for case, name in (("lambda","positive"),("wrong","negative")):
        run = runs[case]
        steps = []
        for before, after in zip(run.snapshots,run.snapshots[1:]):
            signature = control(before,after)
            if signature not in alternatives:
                raise ValueError(f"no compiled scheduler route for {signature}")
            choices = lean_list(map(str,alternatives[signature]))
            steps.append(f"({choices},{sample(after)})")
        if run.outcome.tag == "TypeMismatch":
            want, actual = run.outcome.args
            result = f".mismatch {key(want)} {key(actual)}"
        elif run.outcome.tag == "checked" and not run.outcome.args:
            result = ".checked"
        else:
            raise ValueError("unreviewed public check outcome")
        transfers = ",\n  ".join(steps)
        texts.append(f"def {name} : Omega.DriverFlow.RecordedScheduler.Trace Key :=\n"
                     f"  ⟨{sample(run.snapshots[0])},[\n  {transfers}\n  ],{result}⟩")
    return "\n\n".join(texts)
