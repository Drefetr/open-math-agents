import Lean.CoreM
import Lean.Replay
import Lean.Util.FoldConsts

/-!
Replay all proof declarations in this study, including their transitive
dependencies outside Lean itself, including the needed Mathlib bodies.
Read their objects as data only, never importing them into the initial
environment. The module list only accelerates discovery. A missing
dependency fails the check. Run from the project root.

* No arguments: use the list and replay.
* counts: use the list and stop before replay.
* inventory: discover the dependencies without the list, printing each
  needed baseline module on an "input " line. Does not perform replay.
* full: discover without the list, then replay.
-/

open Lean

private def inStudy (mod : Name) : Bool :=
  Name.isPrefixOf `Witness16 mod || Name.isPrefixOf `WitnessOrder mod ||
  Name.isPrefixOf `Prescription mod || Name.isPrefixOf `Cap94 mod || [
   `General93Masks, `General93Check, `General93Data, `General93Top,
    `General93Sum, `General93Row, `General93Floor, `General93Witness, `General94Witness, `General94Floors, `GeneralInactiveIncidence, `General94Contact,
   `General94Profile, `General94Walk, `General94Direct,
   `GeneralCap15Shortcut, `GeneralWalkRank, `GeneralActiveLoad,
   `GeneralDirectPrices, `GeneralDirectWalk, `GeneralCap15Witness,
   `GeneralCap15Prices, `GeneralCap15Endpoint, `GeneralCap15Direct,
   `GeneralComparison49, `GeneralCap15NinetyNine,
   `GeneralCap14Prices, `GeneralCap14Intrinsic, `GeneralCap14Contact,
   `GeneralCap14Pool, `GeneralCap14ActiveRank, `GeneralCap14Repair,
   `GeneralCap14Paths, `GeneralCap14Cuts, `GeneralCap14Bare,
   `GeneralCap14Hits, `GeneralCap14Scalar, `GeneralCap14Width,
   `GeneralCap14Walk, `GeneralCap14Endpoint, `GeneralCap14Boundary,
   `GeneralCap14Direct, `GeneralSafeDensity, `GeneralContactBudget,
   `GeneralContactComponents, `GeneralWitnessRelabel, `GeneralWitness16,
   `GeneralWitnessOrder, `GeneralCap14Average, `GeneralCap14Restriction,
   `GeneralCap14SmallPrices, `GeneralCap14SmallScalar, `GeneralCap14Literal].contains mod

private def phase (m : Name) : Nat :=
  if !inStudy m then 0
  else if Name.isPrefixOf `Cap94 m || [
    `General93Masks, `General93Check, `General93Data, `General93Top,
    `General93Sum, `General93Row, `General93Floor, `General93Witness, `General94Witness, `General94Floors, `GeneralInactiveIncidence, `General94Contact,
    `General94Profile, `General94Walk, `General94Direct,
    `Prescription.Twelve, `WitnessOrder.Response, `WitnessOrder.EightLoad,
    `WitnessOrder.CommonExterior, `WitnessOrder.Survival, `WitnessOrder.Reach,
    `WitnessOrder.Payers, `WitnessOrder.Recipients, `WitnessOrder.Density,
    `WitnessOrder.SmallDensity, `WitnessOrder.SlackOne, `WitnessOrder.Exterior94,
    `WitnessOrder.SmallStars, `WitnessOrder.FourTens, `WitnessOrder.TightCuts,
    `WitnessOrder.TenRetention, `WitnessOrder.LightLimit, `WitnessOrder.Order23,
    `WitnessOrder.ClientFive, `WitnessOrder.TwelveRetained, `WitnessOrder.SharpDebits,
    `WitnessOrder.SecondSurvivor, `WitnessOrder.WeightedMasks, `WitnessOrder.SharpReceipts,
    `WitnessOrder.SharpDensity].contains m then 7
  else if [`GeneralWalkRank, `GeneralActiveLoad, `GeneralDirectWalk, `GeneralCap15Witness, `GeneralCap15Prices,
      `GeneralCap15Endpoint, `GeneralCap15Direct, `GeneralComparison49,
      `GeneralCap15NinetyNine].contains m then 6
  else if Name.isPrefixOf `Witness16 m || [`GeneralWitnessRelabel,`GeneralWitness16].contains m then 2
  else if Name.isPrefixOf `Prescription m then 3
  else if Name.isPrefixOf `WitnessOrder m || m == `GeneralWitnessOrder then 4
  else if [`GeneralCap14Average,`GeneralCap14Restriction,`GeneralCap14SmallPrices,
      `GeneralCap14SmallScalar,`GeneralCap14Literal].contains m then 5
  else 1

private structure Catalogue where
  entries : Std.HashMap Name (Name × ConstantInfo)
  roots : List Name

private def hints : IO (List Name) := do
  let lines ← IO.FS.lines "Cap14Research/ReplayModules.txt"
  return lines.toList.filterMap fun line =>
    let key := line.trimAscii.toString
    -- Even a numeric filename, as in ErdosProblems.151, is a string component.
    if key.isEmpty then none else some ((key.splitOn ".").foldl Name.str .anonymous)

/-- For an equation generated in one of our files, compare the proof
as well as the statement. Different library modules can prove the same
private equation in different ways. As in Lean.Replay, allow those
library duplicates on matching type, universe parameters and names.
The chosen proof is still checked by the kernel if it is used. -/
private def compatible (inProof : Bool) (a b : ConstantInfo) : Bool :=
  a.name == b.name && a.type == b.type && a.levelParams == b.levelParams &&
  match a,b with
  | .thmInfo u, .thmInfo v => u.all == v.all && (!inProof || u.value == v.value)
  | .thmInfo _, _ | _, .thmInfo _ => false
  | _, _ => a.value? (allowOpaque := true) == b.value? (allowOpaque := true)

private def index (base : Environment) (discover : Bool) : IO Catalogue := do
  let mut seen : Std.HashSet Name := {}
  let mut todo := [`General93Floor, `General93Witness, `General94Direct, `GeneralCap15NinetyNine, `GeneralCap14Direct, `GeneralCap14Literal, `GeneralContactComponents,
    `GeneralContactBudget]
  unless discover do todo := todo ++ (← hints)
  let mut entries : Std.HashMap Name (Name × ConstantInfo) := {}
  let mut roots : List Name := []
  let mut count := 0
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if (base.getModuleIdx? name).isSome || seen.contains name then continue
    seen := seen.insert name
    let file ← findOLean name
    let mut files := #[file]
    for level in [OLeanLevel.server, OLeanLevel.private] do
      let part := level.adjustFileName file
      if ← part.pathExists then files := files.push part
    let parts ← readModuleDataParts files
    if inStudy name then count := count + 1
    -- The server and private data are successively more complete views of the
    -- same module. Use its full view once, as for a private import.
    let some (data,_) := parts.back? | throw <| IO.userError s!"Missing data for {name}"
    -- Always follow all imports within the study, regardless of the list.
    for imp in data.imports do
      if discover || inStudy imp.module then todo := imp.module :: todo
    for ci in data.constants do
      if inStudy name && !ci.isUnsafe && !ci.isPartial then
        roots := ci.name :: roots
      if !entries.contains ci.name then
        entries := entries.insert ci.name (name,ci)
      else if let some (other,original) := entries[ci.name]? then
        unless compatible (inStudy name || inStudy other) original ci do
          throw <| IO.userError s!"Conflicting declarations of {ci.name} in {name} and {other}"
        -- A generated equation can also be present in a library module.
        -- Replay its identical proof once, before any project dependents.
        if inStudy other && !inStudy name then
          IO.println s!"Earlier copy of {ci.name} in {name}"
          entries := entries.insert ci.name (name,ci)
  IO.println s!"Read {seen.size} modules outside Lean, including {count} proof modules"
  unless count == 146 do throw <| IO.userError s!"Expected 146 proof modules"
  return ⟨entries,roots⟩

private abbrev Block := Std.HashMap Name ConstantInfo

private def select (base : Environment) (db : Catalogue) : IO (Array Block) := do
  let mut blocks : Array Block := Array.replicate 8 {}
  let mut seen : Std.HashSet Name := {}
  let mut owners : Std.HashSet Name := {}
  let mut todo := db.roots
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if seen.contains name then continue
    seen := seen.insert name
    if let some prev := base.toKernelEnv.find? name then
      if let some (owner,ci) := db.entries[name]? then
        unless compatible (inStudy owner) prev ci do
          throw <| IO.userError s!"Conflict with base declaration {name}"
      continue
    let some (owner,ci) := db.entries[name]?
      | throw <| IO.userError s!"Missing project dependency {name}"
    if let .axiomInfo _ := ci then throw <| IO.userError s!"Project axiom {name}"
    if ci.isUnsafe || ci.isPartial then throw <| IO.userError s!"Unsafe dependency {name}"
    owners := owners.insert owner
    blocks := blocks.modify (phase owner) fun b => b.insert name ci
    for child in ci.getUsedConstantsAsSet do todo := child :: todo
    if let .inductInfo d := ci then
      for sibling in d.all do todo := sibling :: todo
  IO.println s!"Reached {owners.size} modules outside Lean"
  for block in blocks, i in [:blocks.size] do
    let theorems := block.toList.countP fun (_,c) => match c with
      | .thmInfo _ => true
      | _ => false
    IO.println s!"Group {i} contains {block.size} safe declarations with {theorems} theorems"
  return blocks

/-- Divide the pre-existing dependencies into modules according to
actual constant references. No other baseline declaration is admitted. -/
private def baselinePlan (db : Catalogue) (legacy : Block) :
    IO (Array (Name × Block)) := do
  let mut groups : Std.HashMap Name Block := {}
  let mut deps : Std.HashMap Name NameSet := {}
  for (name,ci) in legacy do
    let some (owner,_) := db.entries[name]? | throw <| IO.userError s!"No owner of {name}"
    groups := groups.insert owner ((groups[owner]?.getD {}).insert name ci)
    let mut need := deps[owner]?.getD {}
    for ref in ci.getUsedConstantsAsSet do
      if !legacy.contains ref then continue
      let some (other,_) := db.entries[ref]? | throw <| IO.userError s!"No owner of {ref}"
      if owner != other then need := need.insert other
    deps := deps.insert owner need
  let mut todo := groups.toList
  let mut done : NameSet := {}
  let mut plan := #[]
  while !todo.isEmpty do
    let mut rest : List (Name × Block) := []
    for (owner,block) in todo do
      if (deps[owner]?.getD {}).toList.all (fun dep => done.contains dep) then
        plan := plan.push (owner,block)
        done := done.insert owner
      else
        rest := (owner,block) :: rest
    if rest.length == todo.length then
      throw <| IO.userError s!"Cross-module cycle among {rest.map Prod.fst}"
    todo := rest
  return plan

private def recheck (env : Environment) (block : Block) : IO Environment := do
  let current ← env.replay block
  for (name,ci) in block do
    let some added := current.toKernelEnv.find? name
      | throw <| IO.userError s!"Missing after replay {name}"
    if added.type != ci.type then throw <| IO.userError s!"Type changed during replay {name}"
  return current

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := `Lean}]
  let (_, state) ← importModulesCore imports |>.run
  let base ← finalizeImport state imports {} 0 false false (isModule := true)
  unless [[], ["full"], ["counts"], ["inventory"]].contains args do
    throw <| IO.userError "Expected no argument, full, counts or inventory"
  let db ← index base (args == ["full"] || args == ["inventory"])
  let blocks ← select base db
  let plan ← baselinePlan db blocks[0]!
  IO.println s!"Pre-existing module count {plan.size}"
  if args == ["inventory"] then
    for (owner,_) in plan do IO.println s!"input {owner.toString (escape := false)}"
  if args == ["inventory"] || args == ["counts"] then
    IO.println "Inventory only. No replay requested."
    return
  let mut current := base
  let initial ← IO.monoMsNow
  for (owner,block) in plan, k in [:plan.size] do
    IO.println s!"Replaying {k+1}/{plan.size} {owner} ({block.size})"
    (← IO.getStdout).flush
    current ← recheck current block
  IO.println s!"Rechecked group 0 in {(← IO.monoMsNow)-initial} ms"
  for i in [1:blocks.size] do
    let start ← IO.monoMsNow
    IO.println s!"Rechecking group {i}"
    (← IO.getStdout).flush
    current ← recheck current blocks[i]!
    IO.println s!"Rechecked group {i} in {(← IO.monoMsNow)-start} ms"
  IO.println "Transitive library and project replay OK"
