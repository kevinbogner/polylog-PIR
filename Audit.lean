import Proofs

/-!
Check the three statements and all theorem dependencies in the project.
-/

example : PolyPIR.PolylogPIR := PolyPIR.polylogPIR
example : PolyPIR.PolynomialPIR := PolyPIR.polynomialPIR
example : OneBitPIR.PolynomialPIR := OneBitPIR.polynomialPIR

#print axioms PolyPIR.polylogPIR
#print axioms PolyPIR.polynomialPIR
#print axioms OneBitPIR.polynomialPIR

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let some idx := env.getModuleIdx? `Statement
    | throwError "Missing Statement."
  for imp in env.header.moduleData[idx]!.imports do
    unless imp.module == `Init || imp.module == `Mathlib do
      throwError "Unexpected statement import {imp.module}."
  let mut modules : Std.HashSet Name := {}
  for file in ← (System.FilePath.mk ".").readDir do
    if file.path.extension == some "lean" then
      if let some stem := file.path.fileStem then
        if stem != "Audit" then modules := modules.insert (Name.mkSimple stem)
  for dir in #["Sequential", "Dyadic"] do
    for path in ← (System.FilePath.mk dir).walkDir do
      unless path.extension == some "lean" do continue
      let parts := (path.withExtension "").components
      modules := modules.insert (parts.foldl Name.mkStr Name.anonymous)
  for mod in modules do
    unless (env.getModuleIdx? mod).isSome do
      throwError "Missing source module {mod} in the audit imports."
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut count : Nat := 0
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless modules.contains mod do continue
    for ci in data.constants do
      if let .axiomInfo _ := ci then
        throwError "Additional axiom {ci.name} in {mod}."
      if ci.isTheorem then
        let deps ← collectAxioms ci.name
        unless deps.all allowed.contains do
          throwError "Unexpected dependency of {ci.name} on {deps}."
        count := count + 1
  unless count > 0 do throwError "No theorems found."
  logInfo m!"Checked {count} theorem declarations across {modules.size} modules."
