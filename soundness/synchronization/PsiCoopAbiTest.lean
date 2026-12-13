@[extern "omega_psi_coop_table"]
private def linked : IO ByteArray := pure ByteArray.empty

@[extern "omega_psi_coop_call"]
private def invoke (_expected : @& ByteArray) (_slot _input : UInt32) : IO UInt64 := pure 0xffffffffffffffff

def check (cond : Bool) (msg : String) : IO Unit := do
  unless cond do throw <| IO.userError msg

def main : IO Unit := do
  let bytes ← linked
  check (bytes.size == 624) "size"
  for i in [:48] do
    let mode := i / 16
    let bit := i % 16
    let code := ByteArray.mk #[0x89, 0xf8, 0x0f, 0xba, (0xe0 + 8 * mode).toUInt8,
      bit.toUInt8, 0x0f, 0x92, 0xc2, 0x0f, 0xb6, 0xd2, 0xc3]
    check (bytes.extract (13*i) (13*(i+1)) == code) s!"bad code {i}"
    let mask : UInt32 := 1 <<< bit.toUInt32
    let mut cases := #[0, mask, ~~~mask, 0xFFFFFFFF, 0x80000000, 0xAAAAAAAA, 0x55555555]
    for j in [:32] do
      cases := cases.push (1 <<< j.toUInt32)
    for x in cases do
      let word := if mode == 0 then x else if mode == 1 then x ||| mask else x &&& (~~~mask)
      let carry : UInt64 := if x &&& mask == 0 then 0 else 1
      let val ← invoke code i.toUInt32 x
      check (val == (word.toUInt64 ||| (carry <<< 32))) s!"bad result {i}, {x}, {val}"
    for j in [:13] do
      let tampered := code.set! j (code[j]! ^^^ 1)
      check ((← invoke tampered i.toUInt32 0) == 0xffffffffffffffff) s!"bad byte accepted {i} {j}"
    for bad in #[ByteArray.empty, code.extract 0 12, code.push 0] do
      check ((← invoke bad i.toUInt32 0) == 0xffffffffffffffff) s!"bad length {i}"
    for j in #[48, 49, 0xffffffff] do
      check ((← invoke code j 0) == 0xffffffffffffffff) "bad slot"
  IO.println "48 slots, 1872 evaluations, 624 byte mutations, 144 lengths and 144 invalid slots passed"
