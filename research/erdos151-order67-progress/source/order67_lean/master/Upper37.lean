import order67_lean.master.Ceiling37
import order67_lean.master.CutBounds
import order67_lean.master.Prices37E50
import order67_lean.master.Prices37CleanE54
import order67_lean.master.Prices37E22

/-! Bound the internal excess and debt of the order-37 branch. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {r : V → Nat}

set_option maxRecDepth 4096
set_option maxHeartbeats 15000000

theorem p37_e50_grid : band33 p37_e50 p37_e50Root 0 50 18 8 185 = true :=
  by decide +kernel

theorem p37_clean54_grid : band33 p37_clean54 p37_clean54Root 482888784450 54 16 0 7 29 = true :=
  by decide +kernel

theorem upper37 (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (done : Complete G) (bad : ¬ Colourable (marked G)) (eq : Reduction.highCount G = 37)
    (floor : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (L : Links G r) (h : Inputs L) (ret : ∀ v, Retains G v (r v)) :
    exc (J G) ≤ 52 ∧ (8 ≤ crossing G → exc (J G) ≤ 48) := by
  have hi := (ceiling37 k cap eq L (fromInputs h stop)).2
  have := support_bound k cap
  have maxSize : supportSize G + 37 ≤ 67 := by omega
  have top : supportSize G ≤ 30 := by omega
  have fl : WitnessCore.OrderFloor G 27 := fun _ w => Nat.le_trans (by decide : 27 ≤ 28) (floor _ w)
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have room : 67 ≤ 2 + 37 + supportSize G := by omega
  have paid := force32_payment k cap stop bad (by omega) fl ex (by omega) nine ten ret
  have d := internal_le_debt k cap
  have debtHi := debt_upper G
  have even := internal_even G
  have := crossing_identity k
  have := full_le_debt k cap
  have large : 8 + exc (J G) ≤ debt G → exc (J G) ≤ 48 := by
    intro b
    apply Int.le_of_not_gt
    intro gt
    have cost := Across.zero_bound (c := p37_e50) (r := r) k cap eq p37_e50Root room
      (by decide +kernel)
    have cut := band33_sound p37_e50_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (across_price k cap stop eq L h p37_e50_checked p37_e50_private cost cut)
      (by rw [p37_e50_upper]; decide) paid
  refine ⟨?_,fun c => large (by omega)⟩
  apply Int.le_of_not_gt
  intro gt
  have few : crossing G ≤ 7 := by
    by_contra b
    have := large (by omega)
    omega
  have := small_cut_bounds k cap stop done few
  have small : 29 ≤ supportSize G := by omega
  have ample : 67 ≤ 1 + 37 + supportSize G := by omega
  have cost := Across.zero_bound (c := p37_clean54) (r := r) k cap eq p37_clean54Root ample
    (by decide +kernel)
  have cut := band33_sound p37_clean54_grid small maxSize (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact exclude (clean_price few k cap stop eq L h p37_clean54_checked p37_clean54_private cost cut)
    (by rw [p37_clean54_upper]; decide) paid

private theorem grid :
    (List.range 16).all (fun i =>
        let e := 22 + 2*(i : Int)
        let q := (58:Int)
        (List.range (186-q).toNat).all fun j =>
          let d := q + (j : Int)
          decide (scale * (3 * loss32 e d) - (0 + p37_e22.e*e + p37_e22.debt*d) +
            p37_e22.one - p37_e22Root.xa*e ≤ p37_e22.f.cut)) = true :=
  by decide +kernel

theorem bounds37 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 37) (floor : WitnessCore.OrderFloor G 28)
    (lo : 22 ≤ exc (J G)) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    exc (J G) ≤ 52 ∧ debt G ≤ 57 ∧ (8 ≤ crossing G → exc (J G) ≤ 48) := by
  have k := f.free
  have cap := f.cap
  have bad := f.bad
  have ex := f.individual
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  obtain ⟨hi,largeCut⟩ := upper37 k cap stop done bad eq floor ex nine ten L h ret
  refine ⟨hi,?_,largeCut⟩
  have := f.top
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have room : 67 ≤ 2 + 37 + supportSize G := by omega

  have even := f.even
  have debtHi := debt_upper G
  have paid := force32_payment k cap stop bad (by omega) f.floor ex (by omega) nine ten ret
  apply Int.le_of_not_gt
  intro large
  have cost := Across.zero_bound (c := p37_e22) (r := r) k cap eq p37_e22Root room
    (by decide +kernel)
  have test := grid
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
  have u := test ((exc (J G)-22)/2).toNat (by omega)
  rw [show 22+2*(((exc (J G)-22)/2).toNat : Int) = exc (J G) by omega] at u
  have cut := u (debt G - 58).toNat (by omega)
  rw [show 58+((debt G - 58).toNat : Int) =
    debt G by omega] at cut
  refine exclude (across_price k cap stop eq L h p37_e22_checked p37_e22_private cost ?_)
    (by rw [p37_e22_upper]; decide) paid
  unfold livePrice acrossCost
  rw [show p37_e22.live = 0 by rfl,show p37_e22Root.ai2 = 0 by rfl]
  simp only [Int.natCast_zero,Int.zero_mul,Int.mul_zero,Int.zero_add] at *
  exact cut

end Erdos151.Order67.Master
