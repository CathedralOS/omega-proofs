"""Translate synchronization predicates from an explicit Omega checkout.

This accepts a deliberately narrow grammar. The hand-written translations
of get, is_some_and, all and the countdown loop are part of the trust base.
No compiler source is executed or inserted verbatim into Lean.
"""
from pathlib import Path
import re


PROGRESS = "source/subsystems/compiler/source-to-psi/pipeline/03_check/06_lowered-psi-to-checked-psi/private_progress.omg"
EVIDENCE = "source/subsystems/compiler/psi/progress_evidence.omg"
PSI = "source/subsystems/compiler/psi/psi.omg"
DRIVER = "source/subsystems/compiler/psi-to-native/driver/driver.omg"
WASM = ("source/subsystems/compiler/psi-to-native/pipeline/03_emit/"
        "05_machine-program-to-verified-image/wasm/lower_wasm_ops.omg")
OUTPUT = "source/subsystems/compiler/psi-to-native/representations/output_buffer.omg"
CODEC = "source/subsystems/interpreter/psi_wire_codec.omg"
ENCODER = "source/subsystems/interpreter/psi_wire_eval.omg"
WIRE = "source/subsystems/interpreter/psi_wire_progress.omg"
FOUNDATION = "source/subsystems/compiler/foundation/check_state.omg"
CHECK = ("source/subsystems/compiler/source-to-psi/pipeline/03_check/"
         "06_lowered-psi-to-checked-psi/check.omg")
SEAL = CHECK.replace("06_lowered-psi-to-checked-psi/check.omg", "08_checked-psi-to-published-psi/publish.omg")
EXTRACT = CHECK.replace("check.omg", "sync_extract.omg")
RUST = "source-rust/subsystems/compiler/psi/semantics/src/storage/synchronization/sync_model/kernel.rs"
HELD = "source/subsystems/compiler/psi/semantics/lock-order-transfer/lock_order_transfer.omg"
TRANSFER = "source-rust/subsystems/compiler/psi/semantics/src/storage/synchronization/lock_order/transfer.rs"
CONTINUATION = TRANSFER.replace("lock_order/transfer.rs", "private_cells/continuation.rs")
STORAGE = CONTINUATION.replace("continuation.rs", "storage.rs")
LOCATION = CONTINUATION.replace("continuation.rs", "storage/location.rs")
ACTIVATION = CONTINUATION.replace("continuation.rs", "activation.rs")
ANALYZER = TRANSFER.replace("transfer.rs", "analyzer.rs")
COMPACT = "source/subsystems/compiler/psi/semantics/synchronization/kernel.omg"


def body(path: Path, signature: str, indent: str, *, strip_comments: bool = False) -> str:
    source = path.read_text(encoding="utf-8")
    if strip_comments:
        source = re.sub(r"(?m)^ +//.*$", "", source)
    pattern = rf"^{indent}{re.escape(signature)}\((.*?)^{indent}\}}"
    matches = re.findall(pattern, source, flags=re.MULTILINE | re.DOTALL)
    if len(matches) != 1:
        raise ValueError(f"Expected one {signature} in {path}")
    return re.sub(r"\s+", "", matches[0])


def rust_predicate(compiler: Path) -> str:
    predicate = body(compiler / RUST, "fn certifies_lock_edge", "")
    shape = re.fullmatch(
        r"rank:&\[usize\],before:usize,after:usize,aliases:&\[usize\]\)->bool\{"
        r"letSome\(&held\)=rank\.get\(before\)else\{returnfalse;\};"
        r"letlower=\|target:usize\|\{rank\.get\(target\)\.is_some_and\("
        r"\|&value\|value(>=|>)([0-9]+)(&&|\|\|)value(<=|<)held\)\};"
        r"lower\(after\)(&&|\|\|)aliases\.iter\(\)\.copied\(\)\.(all|any)\(lower\)",
        predicate,
    )
    if not shape:
        raise ValueError("Unsupported Rust rank predicate")
    lower, minimum, join, order, combine, quantify = shape.groups()
    return f"""
def projectedRust (rank : List Nat) (edge : Rust.Edge) : Bool :=
  match rank[edge.before]? with
  | none => false
  | some held =>
    let lower := fun target : Nat =>
      rank[target]?.any fun value =>
        decide (value {lower} {minimum}) {join} decide (value {order} held)
    lower edge.after {combine} edge.aliases.{quantify} lower

theorem rustMatches : projectedRust = Rust.certifiesLockEdge := by rfl
#print axioms rustMatches
"""


def compact_predicate(compiler: Path) -> str:
    predicate = body(compiler / COMPACT, "machine unresolved", "    ")
    shape = re.fullmatch(
        r"targets:@\[u64\],remaining:u64,pending:u64,accumulated:u64\)->u64"
        r"requiresremaining<=targets\.lengthterminatesbyremaining\{"
        r"transitionremaining>0\{true->\{letnode:u64=remaining-1;"
        r"letblocked:u64=match\(targets\[node\]([&|])pending\)(!=|==)0\{"
        r"true->pending([&|])\|mc\|::bit_u64\(node\),_->0\};"
        r"unresolved\(targets,node,pending,accumulated\|blocked\)\},_->accumulated\}",
        predicate,
    )
    if not shape:
        raise ValueError("Unsupported Omega pending-mask loop")
    overlap, test, keep = shape.groups()
    operation = {"&": "&&&", "|": "|||"}
    relation = {"!=": "≠", "==": "="}
    return f"""
def projectedCompact (targets : Nat → Compact.Mask) (count : Nat)
    (pending : Compact.Mask) : Compact.Mask :=
  Compact.collect (fun node =>
    if targets node {operation[overlap]} pending {relation[test]} 0
    then pending {operation[keep]} Compact.bit node else 0) count 0

theorem compactMatches : projectedCompact = Compact.unresolved := by rfl
#print axioms compactMatches
"""


def mask_predicates(compiler: Path) -> str:
    text = (compiler / CHECK).read_text(encoding="utf-8")
    operations = {"&": "&&&", "|": "|||", "^": "^^^"}

    def operator(pattern):
        matches = re.findall(pattern, text, re.MULTILINE)
        if len(matches) != 1:
            raise ValueError(f"Expected a single mask transfer matching {pattern!r}")
        return operations[matches[0]]

    # These are distinct call sites. Losing any one of them can omit a hold.
    hold = operator(r"^ +walk_i\(ir, g, blk, idx \+ 1, end_i, held ([&|^]) bit, try_val,")
    ignored = operator(r"^ +walk_i\(ir, g, blk, idx \+ 1, end_i, held ([&|^]) bit, 0,")
    tried = operator(r"^ +true -> held ([&|^]) try_bit,$")
    drop = operator(r"^ +held ([&|^]) \(~bit\)$")
    prior = operator(r"^ +dl_add_lock_edges\(g, held ([&|^]) \(~bit\), lid, worker, 1\);$")
    insert = operator(r"^ +graph\.edge_adj\[current\] = graph\.edge_adj\[current\] ([&|^]) bit;$")
    combine = operator(r"^ +let next_h: u16 = prev_h ([&|^]) held;$")
    clear = operator(r"^ +g\.missing = g\.missing ([&|^]) \(~sbit\);$")
    merge = operator(r"^ +let next_missing: u16 = previous_missing ([&|^]) g\.missing;$")
    test = operator(r"^ +match \(g\.missing ([&|^]) signal\) != 0 && cs\.open_sync_inst == 0 \{$")
    acquire = operator(r"^ +g\.unowned = g\.unowned ([&|^]) \(~bit\);$")
    success = operator(r"^ +true -> g\.unowned ([&|^]) \(~try_bit\),$")
    release = operator(r"^ +g\.unowned = g\.unowned ([&|^]) bit;$")
    union = operator(r"^ +let next_unowned: u16 = previous_unowned ([&|^]) unowned;$")
    missing = operator(r"^ +match \(g\.unowned ([&|^]) bit\) != 0 && cs\.open_sync_inst == 0 \{$")
    return f"""
theorem holdMatches : (fun a b : Order.Mask => a {hold} b) = Extraction.acquire := by rfl
theorem ignoredMatches : (fun a b : Order.Mask => a {ignored} b) = Extraction.acquire := by rfl
theorem tryMatches : (fun a b : Order.Mask => a {tried} b) = Extraction.acquire := by rfl
theorem dropMatches : (fun a b : Order.Mask => a {drop} ~~~b) = Extraction.release := by rfl
theorem priorMatches : (fun a b : Order.Mask => a {prior} ~~~b) = Extraction.release := by rfl
theorem insertMatches : (fun a b : Order.Mask => a {insert} b) = Extraction.insert := by rfl
theorem combineMatches : (fun a b : Order.Mask => a {combine} b) = Extraction.merge := by rfl
#print axioms holdMatches
#print axioms ignoredMatches
#print axioms tryMatches
#print axioms dropMatches
#print axioms priorMatches
#print axioms insertMatches
#print axioms combineMatches
theorem acquireMatches : (fun a b : Ownership.Mask => a {acquire} ~~~b) = Ownership.acquire := by rfl
theorem successMatches : (fun a b : Ownership.Mask => a {success} ~~~b) = Ownership.acquire := by rfl
theorem releaseMatches : (fun a b : Ownership.Mask => a {release} b) = Ownership.release := by rfl
theorem unionMatches : (fun a b : Ownership.Mask => a {union} b) = Ownership.join := by rfl
theorem missingMatches : (fun a b : Ownership.Mask => a {missing} b) = Ownership.missing := by rfl
#print axioms acquireMatches
#print axioms successMatches
#print axioms releaseMatches
#print axioms unionMatches
#print axioms missingMatches
theorem transferMatches : (fun a b : Signals.Mask => a {clear} ~~~b) = Signals.transfer := by rfl
theorem joinMatches : (fun a b : Signals.Mask => a {merge} b) = Signals.join := by rfl
theorem pendingMatches : (fun a b : Signals.Mask => a {test} b) = Signals.pending := by rfl
#print axioms transferMatches
#print axioms joinMatches
#print axioms pendingMatches
"""


def admission_predicates(compiler: Path) -> str:
    sentinel = re.findall(r"^const UNPROVED: u64 = ([0-9]+)u64;$",
                          (compiler / WIRE).read_text(encoding="utf-8"), re.MULTILINE)
    cost = re.fullmatch(
        r"total:u64,extra:u64\)->u64\{matchextra(<|<=|>|>=)UNPROVED-total\{"
        r"true->total([+-])extra,false->UNPROVED\}",
        body(compiler / WIRE, "machine charge", ""),
    )
    gate = re.fullmatch(
        r"cs:@CheckState\)->boolreachesnone\{cs\.ok(&&|\|\|)cs\.open_sync_inst(==|!=)0",
        body(compiler / FOUNDATION, "public machine closed_verdict", ""),
    )
    span = re.fullmatch(
        r"first:u64,count:u64,live:u64\)->bool\{count(==|!=)0\|\|\(first(>|>=)0&&first(<=|<)live"
        r"&&count-1(<=|<)live-first\)",
        body(compiler / WIRE, "machine live_span", ""),
    )
    entries = re.fullmatch(
        r"tag:u8\)->bool\{tag==\|wire\|::(P_OP_[A-Z_]+)\|\|tag==\|wire\|::(P_OP_[A-Z_]+)"
        r"\|\|tag==\|wire\|::(P_OP_[A-Z_]+)",
        body(compiler / WIRE, "machine enters_body", ""),
    )
    calls = body(compiler / WIRE, "machine calls", "")
    if not span or not entries or calls.count(
        "enters_body(tag)->{lettarget:u16=entry(module,graph,module.op_arg0[start]);"
        "graph.callee[start]=target;target!=0}"
    ) != 1:
        raise ValueError("Unsupported live span or worker dispatch")
    codec = (compiler / CODEC).read_text(encoding="utf-8")
    codes = []
    for name in entries.groups():
        values = re.findall(rf"^public const {name}: u8 = ([0-9]+);", codec, re.MULTILINE)
        if len(values) != 1:
            raise ValueError(f"Expected one wire tag for {name}")
        codes.append(values[0])
    zero, positive, inside, fits = span.groups()
    if sentinel != ["18446744073709551615"] or not cost or not gate:
        raise ValueError("Unsupported admission predicate")
    compare, arithmetic = cost.groups()
    join, test = gate.groups()
    return f"""
def projectedLiveSpan (first count live : UInt64) : Bool :=
  count {zero} 0 || (decide (first {positive} 0) && decide (first {inside} live) &&
    decide (count - 1 {fits} live - first))
def projectedEntersBody (tag : UInt8) : Bool :=
  tag == {codes[0]} || tag == {codes[1]} || tag == {codes[2]}
theorem liveSpanMatches : projectedLiveSpan = Wire.liveSpan := by rfl
theorem entersBodyMatches : projectedEntersBody = Wire.entersBody := by rfl
#print axioms liveSpanMatches
#print axioms entersBodyMatches
def projectedCharge (total extra : UInt64) : UInt64 :=
  if extra {compare} Wire.unproved - total then total {arithmetic} extra else Wire.unproved
def projectedVerdict (ok : Bool) (pending : UInt64) : Bool :=
  ok {join} pending {test} 0
theorem chargeMatches : projectedCharge = Wire.charge := by
  unfold projectedCharge Wire.charge
  with_reducible rfl
theorem verdictMatches : projectedVerdict = Wire.closedVerdict := by
  unfold projectedVerdict Wire.closedVerdict
  with_reducible rfl
#print axioms chargeMatches
#print axioms verdictMatches
"""


def atomic_predicates(compiler: Path) -> str:
    psi = (compiler / PSI).read_text(encoding="utf-8")
    codec = (compiler / CODEC).read_text(encoding="utf-8")
    encoder = (compiler / ENCODER).read_text(encoding="utf-8")
    checker = body(compiler / CHECK, "machine observations", "")
    saved = body(compiler / WIRE, "machine observes", "")

    def unique(pattern, source):
        rows = re.findall(pattern, source, re.MULTILINE)
        if len(rows) != 1:
            raise ValueError(f"Expected one atomic expression matching {pattern!r}")
        return rows[0]

    unique(r"letreads:bool=\|progress\|::reads_atomic\(op\);", checker)
    classifier = body(compiler / PROGRESS, "public machine reads_atomic", "")
    names = unique(r"^op:u8\)->bool\{(.+)$", classifier).split("||")
    codes = []
    for term in names:
        name = unique(r"^op==\|psi\|::(OP_ATOMIC_[A-Z]+)$", term)
        codes.append(unique(rf"^public const {name}: u8 = ([0-9]+);", psi))
    predicate = " || ".join(f"op == {op}" for op in codes)
    tag = unique(r"^public const P_OP_ATOMIC_ACCESS: u8 = ([0-9]+);", codec)
    for op in range(71, 76):
        unique(rf"^ +{op} -> P_OP_ATOMIC_ACCESS,", codec)
    shift, mask, test, store = unique(
        r"module\.op_tag\[index\]==\|wire\|::P_OP_ATOMIC_ACCESS&&"
        r"\(\(module\.op_imm\[index\]>>(\d+)\)&(\d+)\)(!=|==)(\d+)$", saved)
    cases = []
    for op in range(71, 74):
        event, bits, order = unique(
            rf"^ +{op} -> a0_is_bor_ptr \| \((\d+)u64 << (\d+)\) \| \(inst\.imm & (\d+)\),$",
            encoder)
        cases.append(f"if op == {op} then address ||| (({event} : Atomic.Word) <<< {bits})"
                     f" ||| (imm &&& {order})")
    simple = "\n  else ".join(cases)
    # The two compound cases have fixed bit layouts. Refuse changes outside
    # the supported grammar instead of projecting a stale expression.
    compound = re.sub(r"\s+", "", unique(r"(?s)^ +74 -> \{(.*?)^ +82 -> pack_op82", encoder))
    cas, rmw = unique(
        r"^letev:u64=(\d+);letfail_o:u64=\(inst\.imm>>4\)&15;letsucc_o:u64=inst\.imm&255;"
        r"letord_bits:u64=matchsucc_o==255\{true->\(ev<<8\)\|255,"
        r"_->\(ev<<8\)\|\(\(fail_o&15\)<<12\)\|\(succ_o&15\)\};a0_is_bor_ptr\|ord_bits\},"
        r"75->\{letrop:u64=\(inst\.imm>>4\)&15;letord:u64=inst\.imm&15;"
        r"a0_is_bor_ptr\|\((\d+)u64<<8\)\|\(\(rop&15\)<<12\)\|\(ord&255\)\},$", compound)
    return f"""
def projectedRead (op : Atomic.Code) : Bool := {predicate}
def projectedObservation (tag : Atomic.Code) (imm : Atomic.Word) : Bool :=
  tag == {tag} && ((imm >>> {shift}) &&& {mask}) {test} {store}
def projectedEncoding (op : Atomic.Code) (address imm : Atomic.Word) : Atomic.Word :=
  {simple}
  else if op == 74 then
    let failure := (imm >>> 4) &&& 15
    let success := imm &&& 255
    address ||| (if success == 255 then (({cas} : Atomic.Word) <<< 8) ||| 255
      else (({cas} : Atomic.Word) <<< 8) ||| ((failure &&& 15) <<< 12) ||| (success &&& 15))
  else
    let operation := (imm >>> 4) &&& 15
    let order := imm &&& 15
    address ||| (({rmw} : Atomic.Word) <<< 8) ||| ((operation &&& 15) <<< 12) ||| (order &&& 255)

theorem readMatches : projectedRead = Atomic.reads := by rfl
theorem observationMatches : projectedObservation = Atomic.observes := by rfl
theorem encodingMatches : projectedEncoding = Atomic.packed := by rfl
#print axioms readMatches
#print axioms observationMatches
#print axioms encodingMatches
"""


def reader_predicates(compiler: Path) -> str:
    source = compiler / PROGRESS
    address = r"letword:u64=did>>6;matchdid>0&&word<64\{true->"
    bit = r"\(1u64<<\(did&63\)\)"
    record = re.fullmatch(
        r"scope:@mutable\|pops\|::ProgressScope,did:u64\)\{" + address
        + r"\{scope\.readers\[word\]=scope\.readers\[word\]([&|^])" + bit + r";\},_->\{\}\}",
        body(source, "machine record_reader", ""),
    )
    covered = re.fullmatch(
        r"scope:@\|pops\|::ProgressScope,did:u64\)->bool\{" + address
        + r"\(scope\.readers\[word\]([&|^])" + bit + r"\)!=0,_->false\}",
        body(source, "public machine covers_reader", ""),
    )
    if not record or not covered:
        raise ValueError("Unsupported reader bitmap")
    operators = {"&": "&&&", "|": "|||", "^": "^^^"}
    put = operators[record[1]]
    get = operators[covered[1]]
    return f"""
def projectedRecord (old : Readers.Word) (id : Nat) := old {put} (1#64 <<< (id &&& 63))
def projectedContains (word : Readers.Word) (id : Nat) :=
  (word {get} (1#64 <<< (id &&& 63))) != 0
theorem recordMatches : projectedRecord = Readers.record := by rfl
theorem containsMatches : projectedContains = Readers.contains := by rfl
#print axioms recordMatches
#print axioms containsMatches
"""


def held_predicates(compiler: Path) -> str:
    source = compiler / HELD
    pair = r"a:HeldLock,b:HeldLock\)->bool\{"
    less = re.fullmatch(
        pair + r"a\.resource_id(<|<=)b\.resource_id\|\|\(a\.resource_id==b\.resource_id"
        r"&&a\.condition(<|<=)b\.condition\)", body(source, "machine held_before", ""))
    same = re.fullmatch(
        pair + r"a\.resource_id==b\.resource_id(&&|\|\|)a\.condition(==|!=)b\.condition",
        body(source, "machine same_hold", ""))
    store = body(compiler / TRANSFER, "fn apply_atomic_store", "")
    keep = re.findall(r"cond\.matches\(scalar\)(==|!=)Some\((true|false)\)\}\);", store)
    if not less or not same or len(keep) != 1:
        raise ValueError("Unsupported hold ordering, equality or release test")
    resource, condition = less.groups()
    both, equal = same.groups()
    comparison, value = keep[0]
    return f"""
def projectedBefore (a b : Holds.Hold) : Bool :=
  decide (a.resource {resource} b.resource) ||
    (a.resource == b.resource && decide (a.condition {condition} b.condition))
def projectedSame (a b : Holds.Hold) : Bool :=
  a.resource == b.resource {both} a.condition {equal} b.condition
def projectedKeep (test : Option Bool) : Bool := test {comparison} some {value}
theorem beforeMatches : projectedBefore = Holds.before := by rfl
theorem sameMatches : projectedSame = Holds.same := by rfl
theorem keepMatches : projectedKeep = Holds.keep := by rfl
#print axioms beforeMatches
#print axioms sameMatches
#print axioms keepMatches
"""


def rust_mask_evidence(compiler: Path) -> str:
    path = compiler / ANALYZER
    join = re.fullmatch(
        r"self,other:Self\)->Self\{ifself(==|!=)other\{self\}else\{Self::MayUnmasked\}",
        body(path, "pub(super) fn join", "    "),
    )
    state = re.fullmatch(
        r"masked:bool,unmasked:bool\)->Self\{match\(masked,unmasked\)\{"
        r"\(true,false\)=>Self::(Masked|Unmasked),\(false,true\)=>Self::(Masked|Unmasked),"
        r"_=>Self::MayUnmasked,\}",
        body(path, "pub(super) fn on_return", "    "),
    )
    text = path.read_text(encoding="utf-8")
    seed = re.findall(r"let mut saw_must_unmasked = mask == MaskState::(Unmasked|MayUnmasked);", text)
    initial = re.findall(r"block_saw_must_unmasked\[entry_idx\] = Some\((true|false)\);", text)
    if not join or not state or len(seed) != 1 or len(initial) != 1:
        raise ValueError("Unsupported Rust mask join, exit or initial fact")
    if "*mask = MaskState::on_return(callee.masks_on_return, callee.unmasked_on_return);" not in (
            compiler / TRANSFER).read_text(encoding="utf-8"):
        raise ValueError("Missing Rust mask transfer at return")
    compare = {"==": "=", "!=": "≠"}
    fact = {"Masked": ".masked", "Unmasked": ".unmasked", "MayUnmasked": ".unknown"}
    return f"""
def projectedMaskJoin (a b : MaskEvidence.Fact) : MaskEvidence.Fact :=
  if a {compare[join[1]]} b then a else .unknown
def projectedReturn (masked unmasked : Bool) : MaskEvidence.Fact :=
  match masked, unmasked with
  | true, false => {fact[state[1]]}
  | false, true => {fact[state[2]]}
  | _, _ => .unknown
def projectedInitial (mask : MaskEvidence.Fact) :=
  (decide (mask = {fact[seed[0]]}), {initial[0]})
theorem maskJoinMatches : projectedMaskJoin = MaskEvidence.join := by rfl
theorem returnMatches : projectedReturn = MaskEvidence.onReturn := by rfl
theorem initialMatches : projectedInitial = MaskEvidence.initial := by rfl
#print axioms maskJoinMatches
#print axioms returnMatches
#print axioms initialMatches
"""


def mask_evidence(compiler: Path) -> str:
    """Read the mask classifier, exposure updates and their consumers."""
    psi = (compiler / PSI).read_text(encoding="utf-8")

    def constant(name, ty):
        rows = re.findall(rf"^public const {name}: {ty} = ([0-9]+);", psi, re.MULTILINE)
        if len(rows) != 1:
            raise ValueError(f"Missing mask opcode {name}")
        return rows[0]

    asm, irq = (constant(name, "u8") for name in ("OP_ASM_INST", "OP_IRQ_MASK"))
    sti, cli = (constant(name, "u64") for name in ("ASM_OP_STI", "ASM_OP_CLI"))
    may = re.fullmatch(
        r"inst:\|psi\|::Inst\)->boolreachesnone\{"
        r"\(inst\.op==\|psi\|::OP_ASM_INST&&inst\.arg0(==|!=)\|psi\|::ASM_OP_STI\)(&&|\|\|)"
        r"\(inst\.op==\|psi\|::OP_IRQ_MASK&&inst\.arg0(==|!=)1\)",
        body(compiler / EXTRACT, "public machine may_unmask", ""),
    )
    must = re.fullmatch(
        r"saw:bool,erased:bool,op:u8,arg:u64\)->boolreachesnone\{match\{erased->(saw|true|false),"
        r"op==\|psi\|::OP_ASM_INST&&arg==\|psi\|::ASM_OP_STI->(true|false),"
        r"op==\|psi\|::OP_IRQ_MASK\|\|\(op==\|psi\|::OP_ASM_INST&&arg==\|psi\|::ASM_OP_CLI\)"
        r"->(true|false),_->saw\}",
        body(compiler / EXTRACT, "machine next_enable", ""),
    )
    update = re.fullmatch(
        r"g:@mutable\|ptab\|::DeadlockGraph,irq_masked:u64,bit:u16\)\{matchirq_masked(==|!=)0\{"
        r"true->\{g\.thread_unmasked_mask=g\.thread_unmasked_mask([&|])bit;\},"
        r"_->\{g\.thread_mask_claims=g\.thread_mask_claims([&|])bit;\}\};",
        body(compiler / CHECK, "machine record_exposure", "    "),
    )
    union = re.fullmatch(
        r"graph:@\|ptab\|::DeadlockGraph\)->u16\{graph\.thread_unmasked_mask([&|])graph\.thread_mask_claims",
        body(compiler / EVIDENCE, "public machine possible_exposure", ""),
    )
    if not all((may, must, update, union)):
        raise ValueError("Unsupported mask evidence rules")
    for name in ("commit_acq", "commit_try"):
        if body(compiler / CHECK, "machine " + name, "    ").count("record_exposure(g,irq_masked,bit);") != 1:
            raise ValueError(f"Missing interrupt exposure update in {name}")
    walk = body(compiler / EXTRACT, "machine block_saw_sti", "    ")
    if "letnext_saw:bool=next_enable(saw,erased,inst.op,inst.arg0);block_saw_sti(ir,idx+1,end_idx,next_saw)" not in walk:
        raise ValueError("Missing block mask update")
    operator = {"&": "&&&", "|": "|||"}
    return f"""
def projectedMay (op arg : Nat) : Bool :=
  (op == {asm} && arg {may[1]} {sti}) {may[2]} (op == {irq} && arg {may[3]} 1)
def projectedEnable (saw erased : Bool) (op arg : Nat) : Bool :=
  if erased then {must[1]}
  else if op == {asm} && arg == {sti} then {must[2]}
  else if op == {irq} || (op == {asm} && arg == {cli}) then {must[3]}
  else saw
def projectedAcquire (s : MaskEvidence.Exposures) (masked : Nat) (bit : Interrupt.Mask) : MaskEvidence.Exposures :=
  if masked {update[1]} 0 then {{s with observed := s.observed {operator[update[2]]} bit}}
  else {{s with claimed := s.claimed {operator[update[3]]} bit}}
def projectedPossible (s : MaskEvidence.Exposures) : Interrupt.Mask :=
  s.observed {operator[union[1]]} s.claimed
theorem mayMatches : projectedMay = MaskEvidence.mayUnmask := by rfl
theorem enableMatches : projectedEnable = MaskEvidence.nextEnable := by rfl
theorem acquisitionMatches : projectedAcquire = MaskEvidence.acquire := by rfl
theorem possibleMatches : projectedPossible = MaskEvidence.possible := by rfl
#print axioms mayMatches
#print axioms enableMatches
#print axioms acquisitionMatches
#print axioms possibleMatches
"""


def order_predicates(compiler: Path) -> str:
    # The source uses tail transitions for short-circuit conjunction.
    shape = re.fullmatch(
        r"graph:@\|ptab\|::DeadlockGraph\)->bool\{graph\.edge_adj\[0\](==|!=)0&&rows\(graph,15\)"
        r"machinerows\(graph:@\|ptab\|::DeadlockGraph,src:u64\)->boolrequiressrc<16terminatesbysrc\{"
        r"transitionsrc>0\{true->\{letrow:u16=effective_row\(graph,possible_exposure\(graph\),src\);"
        r"letvalid:bool=row==0\|\|\(\(row&1\)(==|!=)0&&targets\(graph,row,graph\.order_rank\[src\],15\)\);"
        r"transitionvalid\{true->rows\(graph,src-1\),_->false\}\},_->true\}\}"
        r"machinetargets\(graph:@\|ptab\|::DeadlockGraph,row:u16,rank:u16,dst:u64\)->bool"
        r"requiresdst<16terminatesbydst\{transitiondst>0\{true->\{letbit:u16=1u16<<\(dstasu8\);"
        r"letvalid:bool=\(row&bit\)==0\|\|graph\.order_rank\[dst\](<|<=|>|>=)rank;"
        r"transitionvalid\{true->targets\(graph,row,rank,dst-1\),_->false\}\},_->true\}\}",
        body(compiler / EVIDENCE, "public machine closed_order", ""),
    )
    if not shape:
        raise ValueError("Unsupported lock order certificate")
    zero, reserved, descending = shape.groups()
    return f"""
def projectedTargets (g : Order.Graph) (row rank : Order.Mask) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let valid := (row &&& Order.bit (i + 1)) == 0 ||
      decide ((g.rank (i + 1)).toNat {descending} rank.toNat)
    valid && projectedTargets g row rank i
def projectedRows (g : Order.Graph) : Nat → Bool
  | 0 => true
  | i + 1 =>
    let row := g.edges (i + 1)
    let valid := row == 0 || ((row &&& 1) {reserved} 0 && projectedTargets g row (g.rank (i + 1)) 15)
    valid && projectedRows g i
def projectedOrder (g : Order.Graph) := g.edges 0 {zero} 0 && projectedRows g 15
theorem targetsMatch : projectedTargets = Order.targets := by
  funext g row rank n
  induction n with
  | zero => rfl
  | succ i ih => rw [projectedTargets, Order.targets, ih]
theorem rowsMatch : projectedRows = Order.rows := by
  funext g n
  induction n with
  | zero => rfl
  | succ i ih => rw [projectedRows, Order.rows, ih, targetsMatch]
theorem orderMatches : projectedOrder = Order.closed := by
  unfold projectedOrder Order.closed
  rw [rowsMatch]
#print axioms targetsMatch
#print axioms rowsMatch
#print axioms orderMatches
"""


def replay_predicates(compiler: Path) -> str:
    path = compiler / EVIDENCE
    same = body(path, "machine same_step", "")
    prefix = "x:|pops|::ProgressInst,y:|pops|::ProgressInst)->bool{"
    step = []
    for clause in same.removeprefix(prefix).split("&&"):
        match = re.fullmatch(r"x\.([a-z_]+)(==|!=)y\.\1", clause)
        if not match:
            raise ValueError("Unsupported replay instruction test")
        field, op = match.groups()
        step.append(f"x.{field} {op} y.{field}")

    compare = body(path, "machine same_header", "") + body(path, "machine compare", "")
    if "transitionins_ok&&block_ok&&arg_ok{true->compare(insts,blocks,arguments,ir,base,args,i+1),_->false}" not in compare:
        raise ValueError("Unsupported replay comparison loop")

    def row(name, fields, suffix=r"\},_->false\};"):
        pattern = "&&".join(re.escape(name + "." + field) + "(==|!=)" + re.escape(value)
                            for field, value, _ in fields)
        operators = re.findall(pattern + suffix, compare)
        if len(operators) != 1:
            raise ValueError(f"Unsupported replay {name} comparison")
        return " && ".join(f"x.{field} {op} y.{field}"
                           for (_, _, field), op in zip(fields, operators[0]))

    header = row("h", [("countasu64", "ir.inst_count", "steps.length"),
                       ("blocksasu64", "ir.block_count", "blocks.length"),
                       ("argcasu64", "ir.call_arg_count", "args.length"),
                       ("paramsasu64", "prog.decls[did].param_count", "params"),
                       ("placesasu64", "ir.place_count", "places"),
                       ("valsasu64", "ir.val_count", "vals"),
                       ("result", "ir.ret_type", "result"),
                       ("result_elem", "ir.ret_elem_type", "resultElem")],
                 r"insts:")
    block = row("row", [("startasu64", "b.first_inst", "start"),
                        ("lenasu64", "b.inst_count", "len"),
                        ("termasu64", "b.term_inst", "term"),
                        ("flags", "ir.block_flags[i]", "flags")])
    arg = row("arg", [("value", "ir.call_args[i]", "value"),
                      ("offset", "ir.call_arg_offs[i]", "offset"),
                      ("ty", "ir.call_arg_expected_ty[i]", "ty"),
                      ("elem", "ir.call_arg_expected_elem[i]", "elem")])
    effective = re.fullmatch(
        r"graph:@\|ptab\|::DeadlockGraph,exposed:u16,src:u64\)->u16requiressrc<16\{letbit:u16=1u16<<\(srcasu8\);"
        r"letdirect:u16=graph\.edge_adj\[src\];match\(exposed([&|])bit\)(!=|==)0"
        r"\{true->direct([&|])graph\.irq_lock_mask,_->direct\}",
        body(path, "public machine effective_row", ""),
    )
    if not effective:
        raise ValueError("Unsupported interrupt order augmentation")
    irq = re.fullmatch(
        r"graph:@\|ptab\|::DeadlockGraph\)->bool\{\(graph\.irq_lock_mask([&|])possible_exposure\(graph\)\)(==|!=)0",
        body(path, "public machine irq_disjoint", ""),
    )
    exposed = re.findall(r"g\.thread_unmasked_mask = g\.thread_unmasked_mask ([&|]) held;",
                         (compiler / CHECK).read_text(encoding="utf-8"))
    if not irq or len(exposed) != 1:
        raise ValueError("Unsupported interrupt mask rule")
    operator = {"&": "&&&", "|": "|||"}
    # The branch checks a stored header and the three corresponding
    # slices. The zero-owner branch must scan even if a hint is missing.
    local = re.fullmatch(
        r"prog:@\|pops\|::ProgramArena,ir:@\|psi\|::TerminalMachine,local:@\|chk\|::LocalProgress\)->bool\{"
        r"letdid:u64=ir\.decl_id;transition\{local\.owner(==|!=)0->plain\(ir,ir\.inst_count\),"
        r"did>0&&did(<|<=)4096&&local\.owner(==|!=)did&&fits\(ir,0,0\)&&same_header\(prog,ir,local\.header,did\)"
        r"->compare\(@local\.insts\[\.\.\],@local\.blocks\[\.\.\],@local\.args\[\.\.\],ir,0,0,1\),_->false\}",
        body(path, "machine matches_local", ""),
    )
    protocol = re.fullmatch(
        r"op:u8\)->bool\{\(op(>=|>)\|psi\|::OP_LOCK_ACQUIRE&&op(<=|<)\|psi\|::OP_LOCK_TRY\)\|\|"
        r"\(op(>=|>)\|psi\|::OP_ATOMIC_LOAD&&op(<=|<)\|psi\|::OP_ATOMIC_FENCE\)\|\|"
        r"op(==|!=)\|psi\|::OP_IRQ_MASK\|\|op(==|!=)\|psi\|::OP_IRQ_ACK\|\|"
        r"op(==|!=)\|psi\|::OP_CALL\|\|op(==|!=)\|psi\|::OP_SELECT_MACHINE\|\|"
        r"op(==|!=)\|psi\|::OP_CALL_INDIRECT\|\|op(==|!=)\|psi\|::OP_FOREIGN_CALL\|\|"
        r"op(==|!=)\|psi\|::OP_CALLBACK_THUNK\|\|\(op(>=|>)\|psi\|::OP_PARK&&op(<=|<)\|psi\|::OP_ACT_RELEASE\)",
        body(path, "machine protocol_op", ""),
    )
    scan = body(path, "machine plain", "")
    if not protocol or not local or scan != (
            "ir:@|psi|::TerminalMachine,i:u64)->boolterminatesbyi{transition{i==0->true,"
            "i>=|psi|::MAX_INSTS||protocol_op(ir.insts[i].op)->false,_->plain(ir,i-1)}"):
        raise ValueError("Unsupported local protocol scan")
    psi = (compiler / PSI).read_text(encoding="utf-8")
    def opcode(name):
        values = re.findall(rf"^public const OP_{name}: u8 = ([0-9]+);", psi, re.MULTILINE)
        if len(values) != 1:
            raise ValueError(f"Missing protocol opcode {name}")
        return values[0]

    covers = re.fullmatch(
        r"available:u16,required:u16\)->bool\{\(available([&|])required\)(==|!=)required",
        body(path, "machine covers", ""),
    )
    retention = re.fullmatch(
        r"graph:@\|ptab\|::DeadlockGraph,witness:@\|chk\|::OrderEvidence\)->bool\{"
        r"!witness\.bound(&&|\|\|)\(covers\(graph\.irq_lock_mask,witness\.handlers\)(&&|\|\|)"
        r"covers\(possible_exposure\(graph\),witness\.exposed\)(&&|\|\|)retained_rows\(graph,witness,([0-9]+)\)\)"
        r"machineretained_rows\(graph:@\|ptab\|::DeadlockGraph,witness:@\|chk\|::OrderEvidence,src:u64\)"
        r"->boolrequiressrc<16terminatesbysrc\{transition\{src==0->true,"
        r"!covers\(graph\.edge_adj\[src\],witness\.edges\[src\]\)->false,_->retained_rows\(graph,witness,src-1\)\}\}",
        body(path, "machine retains_order", ""),
    )
    if not covers or not retention:
        raise ValueError("Unsupported order retention check")
    gate = re.fullmatch(
        r"prog:@\|pops\|::ProgramArena,ir:@\|psi\|::TerminalMachine,cs:@\|chk\|::CheckState\)->bool\{"
        r"\|chk\|::closed_verdict\(cs\)(&&|\|\|)retains_order\(@prog\.deadlock,@cs\.order_evidence\)(&&|\|\|)closed_order\(@prog\.deadlock\)(&&|\|\|)irq_disjoint\(@prog\.deadlock\)(&&|\|\|)matchprog\.private_progress_checked\{"
        r"true->cs\.replay_root(==|!=)prog\.private_image\.root&&cs\.replay_decl(==|!=)ir\.decl_id"
        r"(&&|\|\|)same_providers\(@prog\.private_image\.providers,@cs\.progress_providers\)"
        r"&&matches_body\(prog,ir\),_->cs\.replay_root==0&&cs\.replay_decl==0(&&|\|\|)matches_local\(prog,ir,@cs\.local_progress\)\}",
        body(path, "public machine publishable", ""),
    )
    if not gate:
        raise ValueError("Unsupported replay publication rule")
    prior, join, safe, route, root, decl, selection, local_check = gate.groups()
    return f"""
def projectedHeader (x y : Replay.Body) : Bool := {header}
def projectedStep (x y : Replay.Step) : Bool := {" && ".join(step)}
def projectedBlock (x y : Replay.Block) : Bool := {block}
def projectedArg (x y : Replay.Arg) : Bool := {arg}
def projectedRow (s : Interrupt.Summary) (direct bit : Interrupt.Mask) :=
  if (s.thread {operator[effective[1]]} bit) {effective[2]} 0 then direct {operator[effective[3]]} s.handler else direct
theorem rowMatches : projectedRow = Interrupt.row := by rfl
#print axioms rowMatches
def projectedExposure (previous held : Interrupt.Mask) := previous {operator[exposed[0]]} held
def projectedDisjoint (s : Interrupt.Summary) : Bool :=
  (s.handler {operator[irq[1]]} s.thread) {irq[2]} 0
theorem exposureMatches : projectedExposure = Interrupt.expose := by rfl
theorem disjointMatches : projectedDisjoint = Interrupt.disjoint := by rfl
#print axioms exposureMatches
#print axioms disjointMatches
def projectedProtocol (op : Nat) : Bool :=
  (decide (op {protocol[1]} {opcode("LOCK_ACQUIRE")}) && decide (op {protocol[2]} {opcode("LOCK_TRY")})) ||
  (decide (op {protocol[3]} {opcode("ATOMIC_LOAD")}) && decide (op {protocol[4]} {opcode("ATOMIC_FENCE")})) ||
  op {protocol[5]} {opcode("IRQ_MASK")} || op {protocol[6]} {opcode("IRQ_ACK")} ||
  op {protocol[7]} {opcode("CALL")} || op {protocol[8]} {opcode("SELECT_MACHINE")} ||
  op {protocol[9]} {opcode("CALL_INDIRECT")} || op {protocol[10]} {opcode("FOREIGN_CALL")} ||
  op {protocol[11]} {opcode("CALLBACK_THUNK")} ||
  (decide (op {protocol[12]} {opcode("PARK")}) && decide (op {protocol[13]} {opcode("ACT_RELEASE")}))
def projectedLocal (owner id : Nat) (fits isPlain equal : Bool) : Bool :=
  if owner {local[1]} 0 then isPlain
  else if decide (id > 0) && decide (id {local[2]} 4096) && owner {local[3]} id && fits then equal
  else false
theorem protocolMatches : projectedProtocol = Replay.protocol := by rfl
theorem localMatches : projectedLocal = Replay.localRoute := by rfl
#print axioms protocolMatches
#print axioms localMatches
def projectedCovers (a b : Order.Mask) := (a {operator[covers[1]]} b) {covers[2]} b
def projectedRetention (g old : Order.Graph) (irq saved : Interrupt.Summary) (bound : Bool) :=
  !bound {retention[1]} (Replay.covers irq.handler saved.handler {retention[2]} Replay.covers irq.thread saved.thread
    {retention[3]} Replay.retainedRows g old {retention[4]})
theorem coversMatches : projectedCovers = Replay.covers := by rfl
theorem retentionMatches : projectedRetention = Replay.retains := by rfl
#print axioms coversMatches
#print axioms retentionMatches
def projectedPublication (g : Order.Graph) (irq : Interrupt.Summary) (ok retained : Bool) (pending : UInt64) (active : Bool)
    (root checkedRoot id checkedId : Nat) (sameSelection matchesBody matchesLocal : Bool) : Bool :=
  Wire.closedVerdict ok pending {prior} retained {join} Order.closed (Interrupt.augment g irq) {safe} Interrupt.disjoint irq {route}
    if active then checkedRoot {root} root && checkedId {decl} id {selection} (sameSelection && matchesBody)
    else checkedRoot == 0 && checkedId == 0 {local_check} matchesLocal
theorem headerMatches : projectedHeader = Replay.sameHeader := by rfl
theorem stepMatches : projectedStep = Replay.sameStep := by rfl
theorem blockMatches : projectedBlock = Replay.sameBlock := by rfl
theorem argMatches : projectedArg = Replay.sameArg := by rfl
theorem publishableMatches : projectedPublication = Replay.withProviders := by rfl
#print axioms headerMatches
#print axioms stepMatches
#print axioms blockMatches
#print axioms argMatches
#print axioms publishableMatches
"""


def location_predicates(compiler: Path) -> str:
    path = compiler / LOCATION
    whole = re.fullmatch(
        r"&self\)->Option<usize>\{matchself\.root\{Root::Allocation\(home\)if(!?)self\.path\.is_empty\(\)"
        r"=>home\.local_id\(\),_=>None,\}",
        body(path, "pub(super) fn whole_local_id", "    "),
    )
    mark = re.fullmatch(
        r"&mutself,location:&Location\)\{ifletSome\(id\)=location\.whole_local_id\(\)&&"
        r"(!?)self\.async_shared_allocations\.contains\(&id\)\{"
        r"Rc::make_mut\(&mutself\.async_shared_allocations\)\.push\(id\);\}",
        body(compiler / STORAGE, "pub(super) fn mark_async_shared", "    "),
    )
    external = re.fullmatch(
        r"&self\)->bool\{match&self\.root\{Root::Allocation\(home\)=>matches!\(home,Allocation::SharedInput\(_\)\),"
        r"Root::Choice\(homes\)=>\{!homes\.is_empty\(\)&&homes\.iter\(\)\.(all|any)"
        r"\(\|w\|matches!\(w\.value\.allocation,Allocation::SharedInput\(_\)\)\)\}\}",
        body(path, "pub(in super::super) fn only_shared_inputs", "    "),
    )
    asynchronous = re.fullmatch(
        r"&self,shared_allocations:&\[usize\]\)->bool\{ifshared_allocations\.is_empty\(\)\{returnfalse;\}"
        r"match&self\.root\{Root::Allocation\(home\)=>home\.local_id\(\)"
        r"\.is_some_and\(\|id\|shared_allocations\.contains\(&id\)\),Root::Choice\(homes\)=>\{"
        r"!homes\.is_empty\(\)&&homes\.iter\(\)\.(all|any)\(\|w\|\{w\.value\.allocation\.local_id\(\)"
        r"\.is_some_and\(\|id\|shared_allocations\.contains\(&id\)\)\}\)\}\}",
        body(path, "pub(in super::super) fn is_async_shared", "    "),
    )
    if not (whole and mark and external and asynchronous) or body(path, "pub(super) fn local_id", "    ") != (
            "self)->Option<usize>{matchself{Self::Private(id)|Self::ExclusiveInput(id)=>Some(id),"
            "Self::SharedInput(_)=>None,}"):
        raise ValueError("Unsupported Rust allocation sharing rule")
    return f"""
open Continuation.Homes in
def projectedWhole (root : Root) (emptyPath : Bool) : Option Nat :=
  match root with
  | .one h => if {whole[1]}emptyPath then h else none
  | .choice _ => none
def projectedMark (known : List Nat) (root : Continuation.Homes.Root) (emptyPath : Bool) :=
  match projectedWhole root emptyPath with
  | some id => if {mark[1]}known.contains id then known ++ [id] else known
  | none => known
def projectedExternal : Continuation.Homes.Root → Bool
  | .one h => h.isNone
  | .choice hs => !hs.isEmpty && hs.{external[1]} fun h => h.isNone
def projectedAsync (known : List Nat) (root : Continuation.Homes.Root) : Bool :=
  if known.isEmpty then false else
    match root with
    | .one h => h.any fun id => known.contains id
    | .choice hs => !hs.isEmpty && hs.{asynchronous[1]} fun h => h.any fun id => known.contains id
theorem wholeMatches : projectedWhole = Continuation.Homes.whole := by rfl
theorem markMatches : projectedMark = Continuation.Homes.mark := by rfl
theorem externalMatches : projectedExternal = Continuation.Homes.external := by rfl
theorem asyncMatches : projectedAsync = Continuation.Homes.asynchronous := by rfl
#print axioms wholeMatches
#print axioms markMatches
#print axioms externalMatches
#print axioms asyncMatches
"""


def continuation_predicates(compiler: Path) -> str:
    predicate = body(compiler / CONTINUATION, "fn needs_scan", "")
    check = re.fullmatch(
        r"visited:&mutFacts<Suffix,SharedPlaces>,suffix:Suffix,shared:&mutSharedPlaces,"
        r"\)->bool\{ifletSome\(previous\)=visited\.get_mut\(&suffix\)\{"
        r"ifprevious\.entries\(\).(all|any)\(\|\(place,_\)\|shared\.get\(place\).is_(some|none)\(\)\)"
        r"\{returnfalse;\}previous\.retain\(\|place,_\|shared\.get\(place\).is_(some|none)\(\)\);"
        r"\*shared=previous\.clone\(\);\}else\{visited\.insert\(suffix,shared\.clone\(\)\);\}true",
        predicate,
    )
    scan = body(compiler / CONTINUATION, "pub(super) fn unproved", "")
    keys = re.findall(
        r"if!needs_scan\(&mutvisited,\(machine_id,block_id,(first|0)\),"
        r"&mutshared_places,?\)\{continue;\}", scan,
    )
    if check is None or len(keys) != 1:
        raise ValueError("Unsupported Rust continuation scan")
    prior = re.fullmatch(
        r"parents:&mutWholeParents,child:PlaceId,incoming:Option<PlaceId>\)\{"
        r"letparent=parents\.get_or_insert_with\(child,\|\|incoming\);"
        r"if\*parent(!=|==)incoming\{\*parent=None;\}",
        body(compiler / CONTINUATION, "fn record_parent", ""),
    )
    borrow = re.fullmatch(
        r"arg:&StructuralArgument\)->Option<PlaceId>\{\((!?)arg\.path\.is_empty\(\)&&"
        r"arg\.access(!=|==)terminal_psi::StructuralAccess::Owned\)\.then_some\(arg\.place\)",
        body(compiler / CONTINUATION, "fn whole_borrow", ""),
    )
    passes = re.fullmatch(
        r"arg:&StructuralArgument,shared:&SharedPlaces\)->bool\{"
        r"whole_borrow\(arg\)\.is_some_and\(\|place\|shared\.get\(&place\)\.is_(some|none)\(\)\)",
        body(compiler / CONTINUATION, "fn shared_borrow", ""),
    )
    edge = re.fullmatch(
        r"dest:&terminal_psi::Block,args:&\[StructuralArgument\],shared:&SharedPlaces,\)->SharedPlaces\{"
        r"letmutnext=shared\.clone\(\);forplaceinsuper::activation::rebound_places\(dest\)"
        r"\{next\.remove\(&place\);\}for\(formal,arg\)indest\.structural_parameters\.iter\(\)\.zip\(args\)"
        r"\{if(!?)shared_borrow\(arg,shared\)\{next\.insert\(formal\.place,\(\)\);\}\}next",
        body(compiler / CONTINUATION, "fn edge_shared", "", strip_comments=True),
    )
    rebound = body(compiler / ACTIVATION, "pub(super) fn rebound_places", "")
    if not passes or not edge or rebound != (
            "block:&Block)->implIterator<Item=PlaceId>+'_{block.structural_parameters.iter().map(|arg|arg.place)"
            ".chain(block.operations.iter().filter_map(|op|op.result.as_structural().map(|res|res.place)),)"):
        raise ValueError("Unsupported structural edge transfer")
    observed = body(compiler / CHECK, "machine observations", "")
    close = body(compiler / CHECK, "machine close_progress", "")
    # Main's closed replay treats a matched, one-row unit return as
    # transparent. Check the complete exception before using the masked scan.
    unit = body(compiler / CHECK, "machine calls_unit_return", "")
    owner = re.findall(r"row.ownerasu64(==|!=)callee", unit)
    if len(owner) != 1 or unit != (
        "image:@|pops|::ProgressImage,call:|psi|::Inst)->bool{letcallee:u64=call.arg0;"
        "transitioncall.op==|psi|::OP_CALL&&call.type_id==|psi|::TY_UNIT&&callee>0&&callee<|arena|::MAX_DECLS{"
        "true->{letheader:|pops|::ProgressHeader=image.headers[callee];letstart:u64=header.firstasu64;"
        "transitionheader.count==1&&header.blocks==1&&header.result==|psi|::TY_UNIT&&header.paramsasu64==call.imm"
        "&&start>0&&start<=image.count&&start<2048{true->{letrow:|pops|::ProgressInst=image.insts[start];"
        f"row.ownerasu64{owner[0]}callee&&row.op==|psi|::OP_RETURN&&row.a==0&&(row.flags&|psi|::INST_ERASED)==0}},"
        "_->false}},_->false}"
    ):
        raise ValueError("Unsupported closed unit return")
    call = re.findall(r"calls(\|\||&&)\(live(&&|\|\|)call\)", observed)
    if len(call) != 1 or observed != (
        "image:@|pops|::ProgressImage,matched:bool,ir:@|psi|::TerminalMachine,remaining:u64,first:u64,"
        "calls:bool)->Observationsrequiresremaining<|psi|::MAX_INSTSterminatesbyremaining{"
        "transitionremaining>0{true->{letop:u8=ir.insts[remaining].op;"
        "letlive:bool=(ir.inst_flags[remaining]&|psi|::INST_ERASED)==0;"
        "letreads:bool=|progress|::reads_atomic(op);"
        "letcall:bool=may_reenter(op)&&!(matched&&calls_unit_return(image,ir.insts[remaining]));"
        "letnext:u64=matchlive&&reads{true->remaining,_->first};"
        f"observations(image,matched,ir,remaining-1,next,calls{call[0][0]}(live{call[0][1]}call))}},"
        "_->Observations{first_read:first,calls:calls}}"
    ) or close.count(
        "letreplay:bool=mode!=CHECK_RETAIN&&prog.private_progress_checked;"
        "letmatches:bool=replay&&|evidence|::matches_body(prog,ir);"
        "letfound:Observations=observations(@prog.private_image,matches&&mode==CHECK_CLOSED,"
        "ir,ir.inst_count,0,false);"
    ) != 1:
        raise ValueError("Unsupported closed observation scan")
    leaf = re.findall(
        r"mode(!=|==)CHECK_RETAIN&&(!?)found.calls&&has_forward_control_flow\(ir,1\)->true,", close)
    if prior is None or borrow is None or len(leaf) != 1:
        raise ValueError("Unsupported alias or leaf rule")
    source = (compiler / PSI).read_text(encoding="utf-8")
    bound = re.fullmatch(
        r"block:u64,target:u64,count:u64\)->bool\{block(<|<=)target&&target(<=|<)count",
        body(compiler / CHECK, "machine forward_target", ""),
    )
    forward = re.fullmatch(
        r"ir:@\|psi\|::TerminalMachine,block:u64,first:u64,i:u64\)->bool"
        r"requiresblock<\|psi\|::MAX_BLOCKS,i<\|psi\|::MAX_INSTSterminatesbyi\{"
        r"letoperation:\|psi\|::Inst=ir\.insts\[i\];letforward:bool=matchoperation\.op\{"
        r"\|psi\|::OP_JUMP->forward_target\(block,operation\.(arg0|arg1|imm),ir\.block_count\),"
        r"\|psi\|::OP_BRANCH->forward_target\(block,operation\.(arg0|arg1|imm),ir\.block_count\)"
        r"(&&|\|\|)forward_target\(block,operation\.(arg0|arg1|imm),ir\.block_count\),_->true\};"
        r"transition\{!forward->false,i>first->check_successors\(ir,block,first,i-1\),"
        r"_->true\}",
        body(compiler / CHECK, "machine check_successors", ""),
    )
    block_check = body(compiler / CHECK, "machine check_block", "") == (
        "ir:@|psi|::TerminalMachine,block:u64)->boolrequiresblock<|psi|::MAX_BLOCKS{"
        "letrow:|psi|::Block=ir.blocks[block];letterminator:u64=row.term_inst;"
        "transitionterminator>0&&terminator<|psi|::MAX_INSTS&&terminator<=ir.inst_count"
        "&&row.first_inst>0&&row.first_inst<=terminator&&row.inst_count==terminator-row.first_inst+1"
        "{true->check_successors(ir,block,row.first_inst,terminator),_->false}"
    )
    traversal = body(compiler / CHECK, "machine has_forward_control_flow", "") == (
        "ir:@|psi|::TerminalMachine,block:u64)->boolrequiresblock<=|psi|::MAX_BLOCKS"
        "terminatesby|psi|::MAX_BLOCKS-block{transition{block>ir.block_count->true,"
        "block<|psi|::MAX_BLOCKS->{transitioncheck_block(ir,block)"
        "{true->has_forward_control_flow(ir,block+1),_->false}},_->false}"
    )
    if not (bound and forward and block_check and traversal):
        raise ValueError("Unsupported forward control-flow rule")
    jump, branch = (re.findall(rf"^public const OP_{name}: u8 = ([0-9]+);", source, re.MULTILINE)
                    for name in ("JUMP", "BRANCH"))
    if len(jump) != 1 or len(branch) != 1:
        raise ValueError("Unsupported control opcodes")
    terms = body(compiler / CHECK, "machine may_reenter", "").removeprefix("op:u8)->bool{")
    tests = []
    for term in terms.split("||"):
        match = re.fullmatch(r"op(==|!=)\|psi\|::(OP_[A-Z_]+)", term)
        if match is None:
            raise ValueError("Unsupported reentry predicate")
        code = re.findall(rf"^public const {match[2]}: u8 = ([0-9]+);", source, re.MULTILINE)
        if len(code) != 1:
            raise ValueError(f"Missing reentry opcode {match[2]}")
        tests.append(f"op {match[1]} {code[0]}")
    neg = {"!=": "!", "==": ""}
    offset = "k.first" if keys[0] == "first" else "0"
    test = {"some": "", "none": "!"}
    return f"""
def projectedParent (prior incoming : Option Nat) : Option Nat :=
  if prior {prior[1]} incoming then none else prior
def projectedBorrow (empty owned : Bool) (place : Nat) : Option Nat :=
  if {borrow[1]}empty && {neg[borrow[2]]}owned then some place else none
def projectedPasses (a : Continuation.Argument) (facts : Continuation.Shared) : Bool :=
  (projectedBorrow a.empty a.owned a.place).any fun place => {test[passes[1]]}facts.contains place
def projectedSend (e : Continuation.Aliases.Edge) (facts : Continuation.Shared) :=
  facts.filter (fun p => !e.rebound.contains p) ++
    (e.bindings.filter fun pair => {edge[1]}projectedPasses pair.2 facts).map Prod.fst
theorem passesMatches : projectedPasses = Continuation.Aliases.passes := by rfl
theorem sendMatches : projectedSend = Continuation.Aliases.send := by rfl
#print axioms passesMatches
#print axioms sendMatches
def projectedTarget (block dest count : Nat) : Bool :=
  decide (block {bound[1]} dest) && decide (dest {bound[2]} count)
def projectedForward (block count : Nat) (i : Continuation.Forward.Inst) : Bool :=
  if i.op == {jump[0]} then projectedTarget block i.{forward[1]} count
  else if i.op == {branch[0]} then projectedTarget block i.{forward[2]} count {forward[3]} projectedTarget block i.{forward[4]} count
  else true
theorem targetMatches : projectedTarget = Continuation.Forward.target := by rfl
theorem forwardMatches : projectedForward = Continuation.Forward.check := by rfl
#print axioms targetMatches
#print axioms forwardMatches
def projectedReentry (op : Nat) : Bool := {" || ".join(tests)}
def projectedUnit (image : Continuation.Image) (x : Continuation.Call) : Bool :=
  let h := image.headers x.callee
  let r := image.insts h.first
  x.op == 13 && x.result == 1 && decide (0 < x.callee) && decide (x.callee < 4096) &&
    h.count == 1 && h.blocks == 1 && h.result == 1 && h.params == x.argc &&
    decide (0 < h.first) && decide (h.first ≤ image.count) && decide (h.first < 2048) &&
    r.owner {owner[0]} x.callee && r.op == 6 && r.arg == 0 && (r.flags &&& 1) == 0
def projectedCall (image : Continuation.Image) (matched calls : Bool) (x : Continuation.Call) :=
  calls {call[0][0]} (x.live {call[0][1]} (projectedReentry x.op && !(matched && projectedUnit image x)))
def projectedLeaf (retained calls forward : Bool) : Bool :=
  {neg[leaf[0][0]]}retained && {leaf[0][1]}calls && forward
theorem parentMatches : projectedParent = Continuation.parentStep := by rfl
theorem borrowMatches : projectedBorrow = Continuation.wholeBorrow := by rfl
theorem reentryMatches : projectedReentry = Continuation.reenters := by rfl
theorem unitMatches : projectedUnit = Continuation.unitReturn := by rfl
theorem callMatches : projectedCall = Continuation.checkedStep := by rfl
theorem leafMatches : projectedLeaf = Continuation.leaf := by rfl
#print axioms parentMatches
#print axioms borrowMatches
#print axioms reentryMatches
#print axioms unitMatches
#print axioms callMatches
#print axioms leafMatches
def projectedSuffix (k : Continuation.Key) : Continuation.Key :=
  ⟨k.machine, k.block, {offset}⟩
def projectedSkip (old incoming : Continuation.Shared) : Bool :=
  old.{check[1]} fun p => {test[check[2]]}incoming.contains p
def projectedMerge (old : Option Continuation.Shared) (incoming : Continuation.Shared) :=
  match old with
  | none => incoming
  | some facts => facts.filter fun p => {test[check[3]]}incoming.contains p
theorem suffixMatches : projectedSuffix = id := by rfl
theorem skipMatches : projectedSkip = Continuation.skip := by rfl
theorem mergeMatches : projectedMerge = Continuation.merge := by rfl
#print axioms suffixMatches
#print axioms skipMatches
#print axioms mergeMatches
"""


def private_replay_predicates(compiler: Path) -> str:
    path = body(compiler / PROGRESS, "machine path", "")
    failure = body(compiler / PROGRESS, "machine fail", "")
    loop = re.search(
        r"transitionrem(>=|>)0&&did<\|arena\|::MAX_DECLS&&pc>0&&pc<2048&&"
        r"pc>=b\.entry\[did\]&&pc<=b\.end\[did\]&&mem\.steps(<=|<)(\d+)&&depth(<=|<)(\d+)"
        r"\{true->\{letnext:PathStep=step\(b,did,pc,stack,mem,depth\);"
        r"transition(!?)next\.cont\{true->path\(b,next\.did,next\.pc,stack,mem,next\.depth,rem-1\),"
        r"_->next\.result\}\},_->(fail\(mem,UNPROVED,pos\)|true|false)\}machinestep", path,
    )
    failed = re.fullmatch(
        r"mem:@mutableMemory,code:u8,pos:u64\)->bool\{mem\.err=code;mem\.pos=pos;(true|false)", failure,
    )
    root = re.search(r"transition\{op.op==\|psi\|::OP_RETURN&&depth(==|!=)0->path_done\(", path)
    if not loop or not failed or not root:
        raise ValueError("Unsupported private replay control flow")
    cutoff = failed[1] if loop[7].startswith("fail") else loop[7]
    return f"""
def projectedAllowed (remaining : Nat) (inBody : Bool) (steps depth : Nat) : Bool :=
  decide (remaining {loop[1]} 0) && inBody && decide (steps {loop[2]} {loop[3]}) && decide (depth {loop[4]} {loop[5]})
def projectedRoot (isReturn : Bool) (depth : Nat) : Bool :=
  isReturn && (depth {root[1]} 0)
def projectedSelect (valid cont result again : Bool) : Bool :=
  if valid then if {loop[6]}cont then again else result else {cutoff}
theorem allowedMatches : projectedAllowed = PrivateReplay.allowed := by rfl
theorem rootMatches : projectedRoot = PrivateReplay.root := by rfl
theorem selectMatches : projectedSelect = PrivateReplay.select := by rfl
#print axioms allowedMatches
#print axioms rootMatches
#print axioms selectMatches
"""


def provider_predicates(compiler: Path) -> str:
    path = compiler / EVIDENCE

    def comparisons(names):
        return "&&".join(rf"a\.{name}(==|!=)b\.{name}" for name in names)

    def lean(names, operators):
        def field(name):
            return "bindings.length" if name == "count" else name
        return " && ".join(f"a.{field(name)} {op} b.{field(name)}"
                           for name, op in zip(names, operators, strict=True))

    fields = ("slot", "arguments", "target", "kind", "implementation")
    settings = ("count", "entry", "target", "open_slots", "plan", "domain", "task_limit", "stack_limit")
    binding = re.fullmatch(
        r"a:\|pops\|::ProgressBinding,b:\|pops\|::ProgressBinding\)->bool\{" + comparisons(fields),
        body(path, "machine same_binding", ""),
    )
    args = r"a:@\|pops\|::ProgressProviders,b:@\|pops\|::ProgressProviders"
    header = re.fullmatch(
        args + r"\)->bool\{transitiona.bound(&&|\|\|)b.bound&&a.count(<|<=)64&&" + comparisons(settings) +
        r"\{true->rows\(a,b,a\.count\),_->false\}machinerows\(" + args +
        r",i:u64\)->boolrequiresi<64terminatesbyi\{transition\{i==0->true,"
        r"!same_binding\(a\.bindings\[i\],b\.bindings\[i\]\)->false,_->rows\(a,b,i-1\)\}\}",
        body(path, "public machine same_providers", ""),
    )
    if not binding or not header:
        raise ValueError("Unsupported provider selection comparison")
    return f"""
def projectedBinding (a b : Replay.Binding) : Bool :=
  {lean(fields, binding.groups())}
def projectedProviders (a b : Replay.Providers) : Bool :=
  if a.bound {header[1]} b.bound && decide (a.bindings.length {header[2]} 64) &&
    {lean(settings, header.groups()[2:])}
  then Replay.sameSlice Replay.sameBinding a.bindings b.bindings else false
theorem bindingMatches : projectedBinding = Replay.sameBinding := by rfl
theorem providersMatch : projectedProviders = Replay.sameProviders := by rfl
#print axioms bindingMatches
#print axioms providersMatch
"""


def provider_capture(compiler: Path) -> str:
    # Reject changes to the one-based live slice, stores, or recursion.
    source = body(compiler / EVIDENCE, "public machine bind_providers", "")
    shape = re.fullmatch(
        r"prov:@\|ptab\|::ProviderTable,saved:@mutable\|pops\|::ProgressProviders\)->bool\{"
        r"saved\.bound=false;transitionprov\.ok(&&|\|\|)prov\.count(<|<=)64\{true->\{"
        r"saved\.entry=prov\.(entry_decl|count);saved\.target=prov\.active_target;"
        r"saved\.open_slots=prov\.allow_unbound;saved\.plan=prov\.task_runtime_plan_mask;"
        r"saved\.domain=prov\.task_runtime_authority_domain;saved\.task_limit=prov\.(task_runtime_wcsu_limit|wcsu_limit_bytes);"
        r"saved\.stack_limit=prov\.(wcsu_limit_bytes|task_runtime_wcsu_limit);saved\.count=prov\.count;"
        r"save_bindings\(prov,saved,prov\.count\);saved\.bound=(true|false);true\},_->false\}"
        r"machinesave_bindings\(prov:@\|ptab\|::ProviderTable,saved:@mutable\|pops\|::ProgressProviders,"
        r"i:u64\)requiresi<64terminatesbyi\{transitioni>0\{true->\{saved\.bindings\[i\]="
        r"\|pops\|::ProgressBinding\{slot:prov\.(slot_decl|prov_decl)\[i\],arguments:prov\.(slot_arg_hash|slot_decl)\[i\],"
        r"target:prov\.(target_id|prov_kind)\[i\],kind:prov\.(prov_kind|target_id)\[i\],"
        r"implementation:prov\.(prov_decl|slot_decl)\[i\]\};save_bindings\(prov,saved,i-1\)\},_->\{\}\}\}",
        source,
    )
    if not shape:
        raise ValueError("Unsupported provider capture")
    return f"""
def projectedBindingAt (t : Replay.Table) (i : Nat) : Replay.Binding :=
  ⟨t.{shape[7]} i, t.{shape[8]} i, t.{shape[9]} i, t.{shape[10]} i, t.{shape[11]} i⟩
def projectedCapture (t : Replay.Table) : Option Replay.Providers :=
  if t.ok {shape[1]} decide (t.count {shape[2]} 64) then
    some ⟨{shape[6]}, t.{shape[3]}, t.active_target, t.allow_unbound, t.task_runtime_plan_mask,
      t.task_runtime_authority_domain, t.{shape[4]}, t.{shape[5]}, Replay.liveRows (Replay.bindingAt t) t.count⟩
  else none
theorem bindingAtMatches : projectedBindingAt = Replay.bindingAt := by rfl
theorem captureMatches : projectedCapture = Replay.capture := by rfl
#print axioms bindingAtMatches
#print axioms captureMatches
"""


def provider_seal(compiler: Path) -> str:
    lookup = body(compiler / EVIDENCE, "public machine matches_providers", "")
    if lookup != (
            "saved:@|pops|::ProgressProviders,prov:@|ptab|::ProviderTable)->bool{"
            "mutablecurrent:|pops|::ProgressProviders;"
            "bind_providers(prov,@mutablecurrent)&&same_providers(saved,@current)"):
        raise ValueError("Unsupported provider lookup")
    source = body(compiler / SEAL, "public machine publish_checked_body_with_providers", "")
    prefix = r"prog:@\|pops\|::ProgramArena,prov:@\|ptab\|::ProviderTable,ir:@\|psi\|::TerminalMachine,"
    shape = re.fullmatch(
        prefix + r"cs:@\|cst\|::CheckState\)->PublishedBodyMeta\{"
        r"letbase:PublishedBodyMeta=publish_checked_body\(prog,ir,cs\);"
        r"transition(!?)base\.ok\{true->base,_->match(!?)\|evidence\|::matches_providers"
        r"\(@cs\.progress_providers,prov\)\{true->check_prov\(prog,prov,ir,base\),"
        r"_->fail_meta\(PUB_ERR_UNCHECKED,ir\.decl_id\)\}\}machinecheck_prov\(" +
        prefix + r"base:PublishedBodyMeta\)->PublishedBodyMeta\{"
        r"letrc:u8=verify_provider_demand_closure\(prog,prov,ir\);"
        r"transitionrc(==|!=)PUB_OK\{true->base,_->fail_meta\(rc,ir\.decl_id\)\}\}",
        source,
    )
    code = re.findall(r"^public const PUB_OK: u8 = (\d+);", (compiler / SEAL).read_text(encoding="utf-8"), re.M)
    if not shape or len(code) != 1:
        raise ValueError("Unsupported provider seal")
    return f"""
def projectedSeal (base matchesProviders : Bool) (status : Nat) : Bool :=
  if {shape[1]}base then base
  else if {shape[2]}matchesProviders then (if status {shape[3]} {code[0]} then base else false)
  else false
theorem sealMatches : projectedSeal = Replay.sealProviders := by rfl
#print axioms sealMatches
"""


def entry_predicates(compiler: Path) -> str:
    psi_append = re.search(
        r"ir\.ok&&\|evidence\|::publishable\(prog,ir,cs\)&&"
        r"\(m\.machine_count(==|!=)0(\|\||&&)m\.progress_root(==|!=)cs\.replay_root\)->\{"
        r"letemitted:bool=check_cap\(prog,ir,cs,m\);transition\{!emitted->false,"
        r"preserves_synchronization\(ir,m,base\)->true,"
        r"_->fail_m\(m,\|pw_cod\|::PSI_ERR_UNCHECKED\)\}\},",
        body(compiler / ENCODER, "public machine append_checked_ir_to_psi", ""),
    )
    native_append = re.fullmatch(
        r"out:@OutputBuffer,root:u64\)->bool\{(!?)out\.progress_bound(\|\||&&)out\.progress_root(==|!=)root",
        body(compiler / OUTPUT, "public machine accepts_progress_root", ""),
    )
    psi_start = re.fullmatch(
        r"m:@PsiModule\)->bool\{m\.progress_root(==|!=)0(\|\||&&)\(m\.progress_root(==|!=)m\.entry_machine_id"
        r"(&&|\|\|)find_machine_slot\(m,m\.entry_machine_id\)(>|>=)0\)",
        body(compiler / CODEC, "public machine progress_entry_matches", ""),
    )
    native_start = re.fullmatch(
        r"out:@OutputBuffer,entry:u64\)->bool\{out\.progress_root(==|!=)0(\|\||&&)\(out\.progress_root(==|!=)entry"
        r"(&&|\|\|)entry(<|<=)([0-9]+)(&&|\|\|)out\.decl_emitted\[entry\](==|!=)1\)",
        body(compiler / OUTPUT, "public machine progress_entry_matches", ""),
    )
    wasm_append = re.search(
        r"&&\(wprog\.func_count(==|!=)0(\|\||&&)wprog\.progress_root(==|!=)cs\.replay_root\)"
        r"&&\(cs\.replay_root==0\|\|is_main==\(cs\.replay_root==ir\.decl_id\)\)"
        r"&&\|evidence\|::extend_assembly\(prog,ir,cs,wprog\.func_count==0,@mutablewprog\.progress\)\{"
        r"true->\{wprog\.progress_root=cs\.replay_root;",
        body(compiler / DRIVER, "public machine wasm_admit_and_lower_body_src", ""),
    )
    wasm_start = re.fullmatch(
        r"wprog:@\|tp\|::WasmProgramTable,index:u32\)->bool\{transition\{"
        r"wprog\.progress_root(==|!=)0->true,index(<|<=)wprog\.import_count->false,"
        r"_->\{letslot:u32=index-wprog\.import_count;slot(<|<=)64&&slot(<|<=)wprog\.func_count"
        r"&&(!?)wprog\.funcs\[slot\]\.is_main&&wprog\.progress_root(==|!=)\(wprog\.funcs\[slot\]\.decl_idasu64\)"
        r"&&wprog\.progress_root(==|!=)\(wprog\.main_decl_idasu64\)\}\}",
        body(compiler / WASM, "machine progress_entry_matches", ""),
    )
    if not (psi_append and native_append and psi_start and native_start and wasm_append and wasm_start):
        raise ValueError("Unknown checked entry guard")
    wa, wb, wc = wasm_append.groups()
    zero, lt, cap, end, neg, selected, declared = wasm_start.groups()
    a, b, c = psi_append.groups()
    d, e, f = native_append.groups()
    g, h, i, j, k = psi_start.groups()
    l, m, n, o, p, bound, q, r = native_start.groups()
    return f"""
def projectedPsiAppend (count saved incoming : Nat) : Bool :=
  count {a} 0 {b} saved {c} incoming
def projectedNativeAppend (bound : Bool) (saved incoming : Nat) : Bool :=
  {d}bound {e} saved {f} incoming
def projectedPsiStart (saved entry slot : Nat) : Bool :=
  saved {g} 0 {h} (saved {i} entry {j} decide (slot {k} 0))
def projectedNativeStart (saved entry emitted : Nat) : Bool :=
  saved {l} 0 {m} (saved {n} entry {o} decide (entry {p} {bound}) {q} emitted {r} 1)
def projectedWasmAppend (count saved incoming : Nat) : Bool :=
  count {wa} 0 {wb} saved {wc} incoming
def projectedWasmStart (saved index imports count selected declared : Nat) (marked : Bool) : Bool :=
  if saved {zero} 0 then true else if index {lt} imports then false else
    let slot := index - imports
    decide (slot {cap} 64) && decide (slot {end} count) && {neg}marked && saved {selected} selected && saved {declared} declared
theorem wasmAppendMatches : projectedWasmAppend = Entry.psiAppend := by rfl
theorem wasmStartMatches : projectedWasmStart = Entry.wasmStart := by rfl
#print axioms wasmAppendMatches
#print axioms wasmStartMatches
theorem psiAppendMatches : projectedPsiAppend = Entry.psiAppend := by rfl
theorem nativeAppendMatches : projectedNativeAppend = Entry.nativeAppend := by rfl
theorem psiStartMatches : projectedPsiStart = Entry.psiStart := by rfl
theorem nativeStartMatches : projectedNativeStart = Entry.nativeStart := by rfl
#print axioms psiAppendMatches
#print axioms nativeAppendMatches
#print axioms psiStartMatches
#print axioms nativeStartMatches
"""


def project(compiler: Path) -> str:
    return ("import Entry\nimport Continuation\nimport MaskEvidence\nimport Holds\nimport LockKernels\nimport SignalMasks\nimport Ownership\nimport Wire\nimport Replay\nimport Atomic\nimport Readers\nopen Omega.Synchronization\n"
            + entry_predicates(compiler) + provider_seal(compiler) + provider_capture(compiler) + provider_predicates(compiler) + private_replay_predicates(compiler) + location_predicates(compiler) + continuation_predicates(compiler)
            + rust_mask_evidence(compiler) + mask_evidence(compiler) + held_predicates(compiler) + rust_predicate(compiler) + compact_predicate(compiler) + mask_predicates(compiler)
            + admission_predicates(compiler) + atomic_predicates(compiler)
            + reader_predicates(compiler) + order_predicates(compiler) + replay_predicates(compiler))
