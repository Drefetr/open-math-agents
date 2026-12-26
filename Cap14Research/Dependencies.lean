import Lean.CoreM
import Lean.Util.FoldConsts

/-!
Supplemental audit of the theorem dependency closures in the built import
smoke test. This executable is outside the proof. Check positive dependencies
as well as exclusions, so replacing a proof by a call to the other route
is visible. The smoke test provides the separate standard axiom reports.
-/

open Lean

private def audit (env : Environment) (root : Name)
    (required denied : List Name) (others : List Name := []) : IO Unit := do
  let kernel := env.toKernelEnv
  let mut todo := root :: others
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let name := todo.head!
    todo := todo.tail!
    if seen.contains name then continue
    seen := seen.insert name
    -- The old scalar interface names the polynomial (n+1)*(n-27).
    -- Permit this definition only for the interface and the combined audit.
    let rhs := name == `Order85Numerics.Cap14Band.contact &&
      (root == `Erdos151.GeneralLower.PaidDeletion.scalar_contact_of_actual_cap || !others.isEmpty)
    if Name.isPrefixOf `Order85Numerics name && !rhs then
      throw <| IO.userError s!"Unexpected legacy numerical dependency {name} under {root}"
    let some ci := kernel.find? name
      | throw <| IO.userError s!"Missing declaration {name} under {root}"
    if let .axiomInfo _ := ci then axioms := axioms.insert name
    for used in ci.getUsedConstantsAsSet do
      if !seen.contains used then todo := used :: todo
  let label := if others.isEmpty then root.toString else "Combined audit"
  IO.println s!"{label} reaches {seen.size} declarations, axioms {axioms.toList}"
  for ax in axioms do
    unless [`propext, `Classical.choice, `Quot.sound].contains ax do
      throw <| IO.userError s!"Unexpected axiom {ax} under {root}"
  for req in required do
    unless seen.contains req do
      throw <| IO.userError s!"Missing dependency {req} under {root}"
  for ban in denied do
    if (kernel.find? ban).isNone then
      throw <| IO.userError s!"Unknown name in exclusion check {ban}"
    if seen.contains ban then
      throw <| IO.userError s!"Unexpected dependency {ban} under {root}"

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

private def auditAll (env : Environment) : IO Unit := do
  let mut roots : List Name := []
  let mut count := 0
  let mut thms := 0
  for info in env.header.modules, data in env.header.moduleData do
    if !inStudy info.module then continue
    count := count + 1
    for ci in data.constants do
      if ci.isUnsafe || ci.isPartial then continue
      if let .thmInfo _ := ci then thms := thms + 1
      roots := ci.name :: roots
  unless count == 146 do throw <| IO.userError s!"Expected 146 proof modules, saw {count}"
  IO.println s!"All {count} proof modules, {roots.length} safe entries, {thms} theorems"
  let first :: rest := roots | throw <| IO.userError "Empty proof inventory"
  audit env first [] [] rest

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let imports : Array Import := #[{module := `GeneralImportSmoke}]
  let (_, state) ← importModulesCore imports |>.run
  let env ← finalizeImport state imports {} 0 false false (isModule := true)
  let lower := `Erdos151.GeneralLower
  let paid := lower ++ `PaidDeletion
  let band := paid ++ `DirectBand
  let direct := paid ++ `colourable_of_cap14
  let scalar := paid ++ `scalar_contact_of_actual_cap
  let pair := lower ++ `cap14_witness_floors
  let independent := [lower ++ `ContactSources, lower ++ `Complete,
    lower ++ `NoSigning, lower ++ `Retained, paid ++ `reduced_cap14_band_excluded_core]
  let walk := [paid ++ `Walk, band ++ `paid_walk, band ++ `endpoint_lower, band ++ `exclude]
  audit env direct [band ++ `paid_walk, band ++ `endpoint_lower, band ++ `active_reserve_85]
    (independent ++ [pair, scalar, band ++ `scalar_of_witness,
      lower ++ `minimal_excess_sixteen, `Erdos151.Prescription.sixty])
  audit env (paid ++ `transversal_min_fifteen) [direct, paid ++ `safe_min_fifteen]
    (independent ++ [pair, scalar, band ++ `scalar_of_witness])
  audit env pair [`Erdos151.Prescription.sixty, `Erdos151.Witness16.excess_sixteen,
      lower ++ `Order27.order_of_limits, lower ++ `Order27.limits_of_exterior]
    (independent ++ walk ++ [direct, scalar, band ++ `scalar_of_witness,
      band ++ `active_reserve_85])
  let energy := band ++ `active_energy_sixteen
  let intrinsic := lower ++ `minimal_excess_sixteen
  let ord := lower ++ `order_floor_twenty_seven
  let comparisons := [band ++ `restrict_average, band ++ `supportPrice_checked,
    band ++ `active_reserve_85, band ++ `support_comparison]
  audit env ord [`Erdos151.Prescription.sixty,
      lower ++ `Order27.order_of_limits, lower ++ `Order27.limits_of_exterior]
    (independent ++ walk ++ [direct, scalar, pair, intrinsic, energy, band ++ `active_reserve_85])
  audit env intrinsic [`Erdos151.Witness16.excess_sixteen]
    (independent ++ walk ++ [direct, scalar, pair, ord, energy, `Erdos151.Prescription.sixty])
  audit env energy [band ++ `survives_max_weight, paid ++ `energy_erase,
      band ++ `single_deletion_price]
    (independent ++ walk ++ [direct, scalar, pair, ord, intrinsic,
      `Erdos151.Prescription.sixty])
  audit env (band ++ `scalar_of_witness) (pair :: comparisons)
    (independent ++ walk ++ [direct, energy, band ++ `width_upper, paid ++ `energy_erase])
  audit env scalar (`Order85Numerics.Cap14Band.contact :: energy :: ord :: comparisons)
    (independent ++ walk ++ [direct, pair, intrinsic, band ++ `scalar_of_witness])
  audit env (band ++ `floor_over_budget) [band ++ `directional_repair, paid ++ `SafeDensity.density]
    (independent ++ walk ++ [direct, pair, scalar, lower ++ `Witness])
  audit env (band ++ `literal_universal_iff) [band ++ `complete_at_H, band ++ `empty_retention,
      band ++ `scalar_iff_noncolourable] (walk ++ [direct, scalar, lower ++ `ContactSources])
  let direct15 := paid ++ `colourable_of_cap15
  let shortcut := paid ++ `no_cap15_of_101_le
  let unused15 := independent ++ [scalar, pair, intrinsic, ord, energy,
      band ++ `scalar_of_witness, `Erdos151.Order67.Selection32.Nine34,
      `Erdos151.Order67.ComparisonFloors.Ten]
  let previous := paid ++ `NonNeighbours
  audit env shortcut [direct, previous ++ `cap14_width, previous ++ `width_sum_le,
      previous ++ `impossible, previous ++ `lift_exclusion]
    (unused15 ++ [band ++ `weighted_walk, lower ++ `order_floor_cap15,
      lower ++ `minimal_excess_fourteen, `Erdos151.Prescription.sixty])
  audit env (paid ++ `Direct15.endpoint_lower) [band ++ `mixed_terminal,
      band ++ `walk_active_load, paid ++ `raw_terminal_width]
    (unused15 ++ [direct, shortcut, direct15])
  audit env direct15 [shortcut, lower ++ `minimal_excess_fourteen, lower ++ `order_floor_cap15,
      band ++ `walk_triangle_rank, band ++ `weighted_walk, band ++ `WalkPrice.bound,
      band ++ `hit_at_sum, paid ++ `Direct15.endpoint_lower,
      paid ++ `Direct15.margins_checked] unused15
  audit env (paid ++ `no_cap15_of_100_le) [direct15, paid ++ `Direct15.terminal_floor] unused15
  audit env (paid ++ `transversal_min_sixteen) [direct15, paid ++ `safe_min_sixteen] unused15
  let defic := paid ++ `Deficiency
  let ramsey := paid ++ `sixteen_le_H_of_99_le
  audit env ramsey [defic ++ `regular40, defic ++ `floor49, defic ++ `floor59,
      defic ++ `floor70, defic ++ `floor84, defic ++ `odd_impossible]
    (unused15 ++ [direct, direct15, shortcut, band ++ `weighted_walk])
  audit env (paid ++ `no_cap15_of_99_le) [ramsey, direct15] unused15
  audit env (paid ++ `transversal_sixteen_of_99_le) [ramsey, direct15] unused15
  let order := lower ++ `Order27
  let at94 := band ++ `At94
  let direct94 := paid ++ `colourable_of_cap15_94
  let unused94 := independent ++ [scalar, pair, ord, energy, band ++ `scalar_of_witness,
      `Erdos151.Order67.Selection32.Nine34, `Erdos151.Order67.ComparisonFloors.Ten]
  audit env (order ++ `witness_profile) [order ++ `excludes_23, order ++ `density_through_27,
      order ++ `ratio_eleven, order ++ `ratio_thirteen, order ++ `sharp_eight_charge,
      order ++ `two_survive, `Erdos151.Prescription.sixty_twelve]
    (unused94 ++ [direct15, shortcut, band ++ `profiled_walk])
  audit env direct94 [order ++ `witness_profile, band ++ `profiled_walk, band ++ `walk_triangle_rank,
      band ++ `inactive_incidence, paid ++ `Tagged.comparison_94, at94 ++ `walk_internal,
      at94 ++ `price_bound, at94 ++ `depth_checked, at94 ++ `margins_checked]
    (unused94 ++ [direct15, shortcut, band ++ `weighted_walk, lower ++ `order_floor_cap15])
  audit env (paid ++ `transversal_min_sixteen_from_94)
    [direct94, direct15, paid ++ `safe_min_sixteen_from_94] unused94
  audit env (order ++ `floor23_of_cap15)
    [order ++ `limits_of_exterior_seven, order ++ `order_of_limits, order ++ `envelope94,
      order ++ `excludes_22, order ++ `envelope_sum, order ++ `order22_profiles,
      order ++ `ten_no_ten, order ++ `ten_cut_bound, order ++ `ten_light_limit,
      order ++ `small_top, order ++ `nine_tens, order ++ `four_tens]
    (unused94 ++ [direct94, direct15, shortcut, order ++ `floor24_of_cap15,
      order ++ `witness_profile, band ++ `profiled_walk])
  let link := order ++ `Link93
  audit env (order ++ `floor24_of_cap15_from_93)
    [order ++ `floor23_of_cap15, order ++ `eleven_cap93, order ++ `top23_of_cap15,
      order ++ `edge23_ceiling, order ++ `sum_links_93, link ++ `links23, link ++ `actual_row,
      link ++ `verify_valid, link ++ `smallCases, link ++ `tenCases]
    (unused94 ++ [direct94, direct15, shortcut, order ++ `floor24_of_cap15,
      order ++ `witness_profile, band ++ `profiled_walk])
  auditAll env
  IO.println "Dependency checks passed"
