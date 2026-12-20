import order67_lean.master.Edge60
import order67_lean.master.Many26
import order67_lean.master.Prices35E32
import order67_lean.master.SevenRows

/-! The final high-excess comparison at 35 highs uses all seven
copies of the exterior mass estimate. Combining the three prices
restricts any large marked cut at excess at most 32. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem fit32 {d : Int} {t : Nat} (bot : 40 ≤ d) (top : d ≤ 57)
    (size : 28 ≤ t) (endT : t ≤ 32) : fits33 p35_e32 p35_e32Root t 32 d := by
  have grid : (List.range 18).all (fun j => (List.range 5).all fun k =>
    decide (fits33 p35_e32 p35_e32Root (28+k) 32 (40 + (j : Int)))) = true :=
      by decide +kernel
  have chk := List.all_eq_true.mp (List.all_eq_true.mp grid
    (d-40).toNat (List.mem_range.mpr (by omega))) (t-28) (List.mem_range.mpr (by omega))
  rw [show 40 + ((d-40).toNat : Int) = d by omega,show 28+(t-28)=t by omega] at chk
  exact of_decide_eq_true chk

theorem exclude_many32_35 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 35) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (floor : WitnessCore.OrderFloor G 28) (size : 28 ≤ supportSize G)
    (e : exc (J G) = 32) (db : debt G ≤ 57) (gap : exc (J G) + 8 ≤ debt G) : False := by
  have k := f.free
  have cap := f.cap
  have := support_bound k cap
  have top : supportSize G ≤ 32 := by omega
  have fits : fits33 p35_e32 p35_e32Root (supportSize G) (exc (J G)) (debt G) := by
    rw [e]
    exact fit32 (by omega) db size top
  have room : 67 ≤ p35_e32Root.lim + p35_e32.H + supportSize G := by
    change 67 ≤ 4 + 35 + supportSize G
    omega
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment k cap stop f.bad (by omega) f.floor f.individual (by omega)
    nine ten ret
  have fees := Selection32.validReduced12 nine ten
  have cost := Across.seven_bound (c := p35_e32) k cap tables floor f.individual (by omega) L
    fees eq p35_e32Root room (show exc (J G) ≤ 32 by omega) (by decide +kernel) db
  exact exclude (seven_price_bound (clean := false) (by simp) k cap stop eq L h
    p35_e32_checked p35_e32_private cost (actual33 (G := G) fits)) (by rw [p35_e32_upper]; decide) paid

theorem residual_many35 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 35) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (floor : WitnessCore.OrderFloor G 28) (size : 28 ≤ supportSize G)
    (hi : exc (J G) ≤ 32) (db : debt G ≤ 57) (many : 8 ≤ crossing G) :
    exc (J G) ≤ 22 ∧ (supportSize G : Int) + debt G ≤ 59 := by
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have gap : exc (J G) + 8 ≤ debt G := by omega
  have small : exc (J G) ≤ 24 := by
    have := f.even
    by_cases le : exc (J G) ≤ 30
    · exact Int.le_of_not_gt fun bad =>
        exclude_many26_35 f stop done eq tables nine ten size (by omega) le db gap
    exact (exclude_many32_35 f stop done eq tables nine ten floor size (by omega) db gap).elim
  have bound : (supportSize G : Int) + debt G ≤ 59 := by
    apply Int.le_of_not_gt
    intro gt
    exact exclude_edge60_35 f stop done eq tables nine ten size f.bottom small db gap (by omega)
  have := f.even
  exact ⟨by omega,bound⟩

end Erdos151.Order67.Master
