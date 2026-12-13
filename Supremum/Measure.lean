import Sharp

/-! Optional proof-size comparison after running check.py.
From the checkout root, use `LEAN_PATH="tmp/sup:$(lake env printenv LEAN_PATH)" lean Supremum/Measure.lean`.
Traverse local dependencies of sharp once. For each theorem, count the
expression objects in its proof, with sharing inside that expression.
This excludes library code and the values of data definitions. -/
open Lean
set_option maxHeartbeats 0
run_cmd do
  let env ← getEnv
  let mut seen : NameSet := {}
  let mut todo := [``KimPark.Sharp.sharp]
  let mut total := 0
  let mut n := 0
  repeat
    let name::tail := todo | break
    todo := tail
    if seen.contains name then continue
    seen := seen.insert name
    let some i := env.getModuleIdxFor? name | continue
    let file := env.header.moduleNames[i.toNat]!
    unless (`Conjectures).isPrefixOf file || (← System.FilePath.pathExists s!"Supremum/{file}.lean") ||
      (← System.FilePath.pathExists s!"tmp/sup/{file}.lean") do continue
    let some info := env.find? name | continue
    todo := info.type.getUsedConstants.toList ++ todo
    let some v := info.value? true | continue
    todo := v.getUsedConstants.toList ++ todo
    if let .thmInfo _ := info then
      n := n+1
      total := total + (← v.numObjs)
  IO.println s!"{n} local theorems, {total} proof expression objects"
