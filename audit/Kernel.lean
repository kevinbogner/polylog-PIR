import Lean.Replay

/-!
Load Lean and Mathlib as the base, then replay all declarations from
the proof modules through the same kernel API as leanchecker.
-/
open Lean

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let base ← importModules #[{module := `Mathlib}, {module := `Lean}] {}
  let proofs ← importModules #[{module := `Proofs}] {}
  for file in ← (System.FilePath.mk ".").readDir do
    unless file.path.extension == some "lean" do continue
    let some stem := file.path.fileStem | continue
    if stem == "Audit" then continue
    unless (proofs.getModuleIdx? (Name.mkSimple stem)).isSome do
      throw <| IO.userError s!"Missing module {stem}."
  for dir in #["Sequential", "Dyadic"] do
    for path in ← (System.FilePath.mk dir).walkDir do
      unless path.extension == some "lean" do continue
      let mod := (path.withExtension "").components.foldl Name.mkStr Name.anonymous
      unless (proofs.getModuleIdx? mod).isSome do
        throw <| IO.userError s!"Missing module {mod}."
  let mut constants : Std.HashMap Name ConstantInfo := {}
  let mut count := 0
  for mod in proofs.header.moduleNames, data in proofs.header.moduleData do
    if (base.getModuleIdx? mod).isSome then continue
    count := count + 1
    for ci in data.constants do
      constants := constants.insert ci.name ci
  for name in #[`PolyPIR.polylogPIR, `PolyPIR.polynomialPIR, `OneBitPIR.polynomialPIR] do
    unless constants.contains name do throw <| IO.userError s!"Missing theorem {name}."
  IO.println s!"Replaying {count} modules over Lean and Mathlib."
  let checked ← base.toKernelEnv.replay constants
  for (name, ci) in constants do
    if ci.isTheorem then
      unless (checked.find? name).isSome do throw <| IO.userError s!"Missing {name}."
  IO.println "Kernel replay passed."
