import order67_lean.master.Ceiling39
import order67_lean.master.Prices39CleanE54
import order67_lean.master.Span39

/-! With at most seven crossing marks, the internal excess cannot
exceed 52. For excess above 54, monotonicity in debt permits a single
check per row of the deletion table. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
open private Force32Walk.grid_debt from order67_lean.master.Force32Walk
variable {G : Host}

set_option maxRecDepth 4096
set_option maxHeartbeats 15000000

private theorem clean_grid39 :
    (List.range 18).all (fun i =>
      let e := 54 + 2*(i:Int)
      (List.range (if e = 54 then 87 else 1)).all fun j =>
        let lo := e+(j:Int)
        let hi := if e = 54 then lo else 140
        decide (scale * (3*loss32 e hi) -
          (p39_clean54.live*28 + p39_clean54.e*e + p39_clean54.debt*lo) + p39_clean54.one -
          acrossCost p39_clean54Root p39_clean54.H 28 e ≤ p39_clean54.f.cut)) = true := by
  decide +kernel

private theorem clean_cut39 (size : supportSize G = 28)
    (lo : 54 ≤ exc (J G)) (hi : exc (J G) ≤ 88) (even : exc (J G) % 2 = 0)
    (d : exc (J G) ≤ debt G) (top : debt G ≤ 140) :
    scale * (3 * loss32 (exc (J G)) (debt G)) - livePrice p39_clean54 G + p39_clean54.one -
      acrossCost p39_clean54Root p39_clean54.H (supportSize G) (exc (J G)) ≤ p39_clean54.f.cut := by
  have test := clean_grid39
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
  have row := test ((exc (J G) - 54) / 2).toNat (by omega)
  rw [show 54 + 2 * (((exc (J G) - 54) / 2).toNat : Int) = exc (J G) by omega] at row
  unfold livePrice
  rw [size,show ((28:Nat):Int) = 28 by rfl]
  by_cases init : exc (J G) = 54
  · simp only [if_pos init] at row
    have v := row (debt G - exc (J G)).toNat (by omega)
    rw [show exc (J G)+((debt G - exc (J G)).toNat : Int) = debt G by omega] at v
    exact v
  simp only [if_neg init] at row
  have v := row 0 (by decide)
  simp only [Int.natCast_zero,Int.add_zero] at v
  have q := Force32Walk.grid_debt (by omega : 18 ≤ exc (J G)) hi even (by omega) top
    (by decide : (140:Int) ≤ 190)
  have m := Int.mul_le_mul_of_nonneg_left d (by decide +kernel : 0 ≤ p39_clean54.debt)
  unfold scale at *
  omega

theorem bounds39 (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 39) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    exc (J G) ≤ 52 := by
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have h := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have hi := (ceiling39 f.free f.cap eq L (fromInputs h stop)).2
  have size := size39 f eq fl
  have paid := force32_payment f.free f.cap stop f.bad (by omega) f.floor f.individual
    hi nine ten ret
  have debtHi := debt_upper G
  have even := internal_even G
  apply Int.le_of_not_gt
  intro large
  have room : 67 ≤ 0 + 39 + supportSize G := by omega
  have cost := Across.zero_bound (c := p39_clean54) (r := r) f.free f.cap eq p39_clean54Root room
    (by decide +kernel)
  have cut := clean_cut39 size (by omega) hi even (internal_le_debt f.free f.cap) (by omega)
  exact exclude (clean_price few f.free f.cap stop eq L h p39_clean54_checked p39_clean54_private cost cut)
    (by rw [p39_clean54_upper]; decide) paid

end Erdos151.Order67.Master
