import Lean.CoreM
import Lean.Replay
open Lean

/-!
Optional compiled-proof audit for the direct cap, excess, prescription, order and scalar proofs.
Run with the same Lean search path as the full build. The audit itself
is never imported by the proof. Trust only the baseline dependencies.
-/

private def directModules : List String := [
  "GeneralCap14Prices",
  "GeneralDirectPrices",
  "GeneralCap14Intrinsic",
  "GeneralCap14Contact",
  "GeneralCap14Pool",
  "GeneralCap14ActiveRank",
  "GeneralCap14Repair",
  "GeneralCap14Paths",
  "GeneralCap14Cuts",
  "GeneralCap14Bare",
  "GeneralCap14Hits",
  "GeneralCap14Scalar",
  "GeneralCap14Width",
  "GeneralCap14Walk",
  "GeneralCap14Endpoint",
  "GeneralCap14Boundary",
  "GeneralCap14Direct",
  "GeneralSafeDensity",
  "GeneralCap15Shortcut",
  "GeneralContactBudget",
  "GeneralContactComponents"]

private def witnessModules : List String := [
  "GeneralCap14Intrinsic",
  "Witness16.Words",
  "Witness16.Board",
  "Witness16.Pairs",
  "Witness16.Bank",
  "Witness16.LightData",
  "Witness16.Shift",
  "Witness16.Programs",
  "Witness16.ProgramsData",
  "Witness16.ProgramChecks",
  "Witness16.Encoding",
  "Witness16.Project",
  "Witness16.Eliminate",
  "Witness16.Masks",
  "Witness16.MaskChecks",
  "Witness16.Screens",
  "Witness16.Pressure",
  "Witness16.Balance",
  "Witness16.Omission",
  "Witness16.Density",
  "GeneralWitnessRelabel",
  "GeneralWitness16"]

private def prescriptionModules : List String := [
  "Prescription.Matrix",
  "Prescription.Frame",
  "Prescription.Heads",
  "Prescription.Shapes",
  "Prescription.Check",
  "Prescription.Tables",
  "Prescription.Block00",
  "Prescription.Block01",
  "Prescription.Block02",
  "Prescription.Block03",
  "Prescription.Block04",
  "Prescription.Block05",
  "Prescription.Block06",
  "Prescription.Block07",
  "Prescription.Block08",
  "Prescription.Block09",
  "Prescription.Block10",
  "Prescription.Block11",
  "Prescription.Block12",
  "Prescription.Block13",
  "Prescription.Block14",
  "Prescription.Block15",
  "Prescription.Census",
  "Prescription.Sixty"]

private def orderModules : List String := [
  "WitnessOrder.Local",
  "WitnessOrder.Cuts",
  "WitnessOrder.Drop",
  "WitnessOrder.Ten",
  "WitnessOrder.Nine",
  "WitnessOrder.Bridge",
  "WitnessOrder.Actual",
  "WitnessOrder.Small",
  "WitnessOrder.Singles",
  "WitnessOrder.Extension",
  "WitnessOrder.Charge",
  "WitnessOrder.Ceilings",
  "GeneralWitnessOrder"]

private def scalarModules : List String := [
  "GeneralCap14Average",
  "GeneralCap14Restriction",
  "GeneralCap14SmallPrices",
  "GeneralCap14SmallScalar",
  "GeneralCap14Literal"]

private def cap15Modules : List String := [
  "GeneralDirectWalk",
  "GeneralWalkRank",
  "GeneralActiveLoad",
  "GeneralCap15Witness",
  "GeneralCap15Prices",
  "GeneralCap15Endpoint",
  "GeneralCap15Direct",
  "GeneralComparison49",
  "GeneralCap15NinetyNine"]

private def order94Modules : List String := [
  "Prescription.Twelve",
  "WitnessOrder.Response",
  "WitnessOrder.EightLoad",
  "WitnessOrder.CommonExterior",
  "WitnessOrder.Survival",
  "WitnessOrder.Reach",
  "WitnessOrder.Payers",
  "WitnessOrder.Recipients",
  "WitnessOrder.Density",
  "WitnessOrder.SmallDensity",
  "General94Witness",
  "WitnessOrder.SlackOne",
  "WitnessOrder.Exterior94",
  "WitnessOrder.SmallStars",
  "WitnessOrder.FourTens",
  "WitnessOrder.TightCuts",
  "WitnessOrder.TenRetention",
  "WitnessOrder.LightLimit",
  "WitnessOrder.Order23",
  "General94Floors",
  "WitnessOrder.ClientFive",
  "WitnessOrder.TwelveRetained",
  "WitnessOrder.SharpDebits",
  "WitnessOrder.SecondSurvivor",
  "Cap94.TaggedPrices",
  "Cap94.TaggedData",
  "Cap94.Offsets",
  "Cap94.CutPrices",
  "Cap94.CutData",
  "GeneralInactiveIncidence",
  "General94Contact",
  "WitnessOrder.WeightedMasks",
  "WitnessOrder.SharpReceipts",
  "WitnessOrder.SharpDensity",
  "General94Profile",
  "General94Walk",
  "Cap94.Deficiency",
  "Cap94.TaggedSum",
  "Cap94.TaggedStep",
  "Cap94.TaggedGraph",
  "Cap94.Inside",
  "Cap94.CutBound",
  "Cap94.Endpoint",
  "Cap94.Gate",
  "General94Direct"]

/-- An equation lemma can be generated independently in different import
branches. Compare the universe parameters, type and proof for each known
duplicate. The first copy is either in the baseline or in the replay set. -/
private def sameEquation (a b : ConstantInfo) : Bool :=
  [`Bool.toNat.eq_1, `Erdos151.Order67.PathRank.bits.eq_1,
   `Erdos151.GeneralLower.Order27.Link93.full.eq_1,
   `Erdos151.GeneralLower.Order27.Link93.num.eq_1,
   `Erdos151.GeneralLower.PaidDeletion.cutMass.eq_1].contains a.name &&
  a.name == b.name && a.type == b.type && a.levelParams == b.levelParams &&
  match a,b with
  | .thmInfo u, .thmInfo v => u.all == v.all && u.value == v.value
  | _, _ => false

private def compilerOnly (n : Name) : Bool :=
  [`Erdos151.GeneralLower.PaidDeletion.DirectBand.finalDebt._unsafe_rec,
   `Erdos151.GeneralLower.PaidDeletion.DirectBand.bonus._unsafe_rec,
   `Erdos151.Witness16.encode._unsafe_rec,
   `Erdos151.Witness16.column._unsafe_rec,
   `Erdos151.Witness16.arrangements._unsafe_rec,
   `Erdos151.Prescription.check._unsafe_rec,
   `Erdos151.GeneralLower.Order27.Link93.submasks._unsafe_rec,
   `Erdos151.GeneralLower.Order27.Link93.fits._unsafe_rec,
   `Erdos151.GeneralLower.Order27.Link93.needs._unsafe_rec,
   Name.num `_private.General93Check 0 ++ `Erdos151.GeneralLower.Order27.Link93.scanHits._unsafe_rec,
   Name.num `_private.General93Check 0 ++ `Erdos151.GeneralLower.Order27.Link93.collectHits._unsafe_rec,
   Name.num `_private.General93Data 0 ++ `Erdos151.GeneralLower.Order27.Link93.batch._unsafe_rec,
   Name.num `_private.Prescription.Matrix 0 ++ `Erdos151.Prescription.pull._unsafe_rec].contains n

def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let (imports, modules) ← match args with
    | [] => pure ((#[{module := `GeneralCap14CoreBandGraph},
        {module := `Order67G11CoreEight}, {module := `Order67G11CoreCharge}] : Array Import),
        directModules)
    | ["witness"] => pure ((#[{module := `GeneralLocal}, {module := `Order67G11CoreEight},
        {module := `order67_lean.master.PairFrontier}, {module := `order67_lean.master.OrbitRun},
        {module := `order67_lean.master.SmallScreenDensity}, {module := `order67_lean.lowerdensity.Double},
        {module := `order67_lean.master.PathSixteen}, {module := `order67_lean.master.PathTransfer}] :
        Array Import), witnessModules)
    | ["prescription"] => pure ((#[{module := `order67_lean.failure65.Triple},
        {module := `order67_lean.failure65.Jay}, {module := `order67_lean.failure65.Boundary},
        {module := `order67_lean.failure65.Padding}] : Array Import), prescriptionModules)
    | ["order"] => pure ((#[{module := `GeneralWitness16}, {module := `GeneralSafeDensity},
        {module := `GeneralHypothesisEquivalence67}, {module := `Prescription.Sixty}] :
        Array Import), orderModules)
    | ["scalar"] => pure ((#[{module := `GeneralCap14Boundary}, {module := `GeneralCap14Width},
        {module := `GeneralWitnessOrder}] : Array Import), scalarModules)
    | ["cap15"] => pure ((#[{module := `GeneralCap15Shortcut}, {module := `GeneralCap14Average},
        {module := `GeneralWitnessOrder}] : Array Import), cap15Modules)
    | ["links93"] => pure ((#[{module := `General93Witness}, {module := `General94Profile},
        {module := `GeneralCap14Pool}, {module := `GeneralCap14ActiveRank},
        {module := `order67_lean.lowerdensity.PriceData}, {module := `order67_lean.lowerdensity.SmallData}] :
        Array Import), ["General93Masks", "General93Check", "General93Data", "General93Top",
          "General93Sum", "General93Row", "General93Floor"])
    | ["order93"] => pure ((#[{module := `General94Floors}] : Array Import), ["General93Witness"])
    | ["order94"] => pure ((#[{module := `GeneralCap15Direct}, {module := `GeneralWitnessOrder},
        {module := `GeneralWitness16}, {module := `WitnessOrder.Actual}, {module := `Prescription.Sixty}] :
        Array Import), order94Modules)
    | _ => throw <| IO.userError "Expected no argument, witness, prescription, order, scalar, cap15, order94, order93 or links93"
  let (_, state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  let mut cs : Std.HashMap Name ConstantInfo := {}
  let mut safeCount := 0
  let mut proofCount := 0
  for name in modules do
    let path ← findOLean name.toName
    let parts ← readModuleDataParts #[path]
    if h : parts.size = 0 then throw <| IO.userError "Missing module data" else
    let data := parts[0].1
    IO.println s!"{name}: {data.constants.size} entries"
    for n in data.constNames, ci in data.constants do
      if let some other := (env.toKernelEnv.find? n).orElse (fun _ => cs[n]?) then
        unless sameEquation other ci do
          throw <| IO.userError s!"Conflicting existing declaration: {n}"
        IO.println s!"Identical generated equation already covered: {n}"
        continue
      if let .axiomInfo _ := ci then throw <| IO.userError s!"Axiom: {n}"
      if let .thmInfo _ := ci then proofCount := proofCount + 1
      if !ci.isUnsafe && !ci.isPartial then safeCount := safeCount + 1
      else if compilerOnly n then
        IO.println s!"Compiler-only entry skipped: {n}"
      else throw <| IO.userError s!"Unexpected unsafe or partial entry: {n}"
      cs := cs.insert n ci
  IO.println s!"Rechecking {safeCount}/{cs.size} safe constants, including {proofCount} theorems"
  let output ← env.replay cs
  for (n,ci) in cs.toList do
    if !ci.isUnsafe && !ci.isPartial && (output.toKernelEnv.find? n).isNone then
      throw <| IO.userError s!"Missing after replay: {n}"
  IO.println "Kernel replay OK"
