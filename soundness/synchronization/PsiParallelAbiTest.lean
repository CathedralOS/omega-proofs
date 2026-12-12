@[extern "omega_psi_parallel_table"]
private def linked : IO ByteArray := pure ByteArray.empty

@[extern "omega_psi_parallel_arch"]
private def architecture : IO UInt32 := pure 0

@[extern "omega_psi_parallel_cpus"]
private def cpus : IO UInt32 := pure 0

@[extern "omega_psi_parallel_call"]
private def invoke (_expected : @& ByteArray) (_slot _addr : UInt32) : IO UInt32 := pure 0xffffffff

private def check (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw <| IO.userError msg

def main : IO Unit := do
  let arch ← architecture
  let count ← cpus
  check (arch == 1 || arch == 2) "unsupported CPU"
  check (count > 0) "no CPUs in affinity mask"
  let bytes ← linked
  let expected := if arch == 1 then ByteArray.mk #[
    0xf0,0x0f,0xba,0x2f,0x00,0x0f,0x92,0xc0,0x0f,0xb6,0xc0,0xc3,
    0xf0,0x0f,0xba,0x37,0x00,0x0f,0x92,0xc0,0x0f,0xb6,0xc0,0xc3,
    0x31,0xc0,0xf0,0x0f,0xc1,0x07,0xc3,0x90,0x90,0x90,0x90,0x90]
    else ByteArray.mk #[
    0x21,0x00,0x80,0x52,0x00,0x80,0xe1,0xb8,0xc0,0x03,0x5f,0xd6,
    0x01,0x00,0x80,0x52,0x00,0x80,0xe1,0xb8,0xc0,0x03,0x5f,0xd6,
    0x00,0xfc,0xdf,0x88,0xc0,0x03,0x5f,0xd6,0x1f,0x20,0x03,0xd5]
  check (bytes == expected) "linked primitive table mismatch"
  let set := bytes.extract 0 12
  let clear := bytes.extract 12 24
  let read := bytes.extract 24 36
  for i in [:3] do
    let code := bytes.extract (12*i) (12*(i+1))
    let slot := i.toUInt32
    let addr : UInt32 := if i == 2 then 17 else 1
    for j in [:12] do
      let tampered := code.set! j (code[j]! ^^^ 1)
      check ((← invoke tampered slot addr) == 0xffffffff) s!"accepted byte mutation {i} {j}"
    for bad in #[ByteArray.empty, code.extract 0 11, code.push 0] do
      check ((← invoke bad slot addr) == 0xffffffff) s!"accepted bad length {i}"
    for a in #[0, 16, 32, 0xffffffff] do
      check ((← invoke code slot a) == 0xffffffff) s!"accepted address {a}"
    for s in #[3, 0xffffffff] do
      check ((← invoke code s addr) == 0xffffffff) s!"accepted slot {s}"
  -- Keep all locks set while publishing all signals to check cell isolation.
  for i in [1:16] do
    let a := i.toUInt32
    check ((← invoke read 2 a) == 0xffffffff) s!"accepted lock read {i}"
    check ((← invoke set 0 a) == 0) s!"initial lock {i}"
    check ((← invoke set 0 a) == 1) s!"held lock {i}"
  for i in [17:32] do
    let a := i.toUInt32
    check ((← invoke read 2 a) == 0) s!"initial signal {i}"
    check ((← invoke set 0 a) == 0) s!"publish {i}"
    check ((← invoke set 0 a) == 1) s!"republish {i}"
    check ((← invoke clear 1 a) == 0xffffffff) s!"accepted signal clear {i}"
  for i in [1:16] do
    let a := i.toUInt32
    check ((← invoke clear 1 a) == 1) s!"held lock lost {i}"
    check ((← invoke clear 1 a) == 0) s!"clear lock {i}"
    check ((← invoke read 2 (a+16)) == 1) s!"signal lost {i}"
  let mut tasks := #[]
  for _ in [:16] do
    tasks := tasks.push (← IO.asTask (invoke set 0 15) .dedicated)
  let mut winners := 0
  for task in tasks do
    let old ← IO.ofExcept (← IO.wait task)
    check (old <= 1) "concurrent set rejected"
    if old == 0 then winners := winners + 1
  check (winners == 1 && (← invoke clear 1 15) == 1) "concurrent lock acquisition"
  IO.println s!"Parallel ABI passed on architecture {arch} with {count} allowed CPUs"
