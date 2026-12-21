import order67_lean.master.Ceiling36
import order67_lean.master.CutBounds
import order67_lean.master.Prices36E48
import order67_lean.master.Prices36CleanE54
import order67_lean.master.Prices36E18

/-! Bound the internal excess and debt of the order-36 branch. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {r : V → Nat}

set_option maxRecDepth 4096
set_option maxHeartbeats 15000000

theorem p36_e48_grid : band33 p36_e48 p36_e48Root (-75377292608) 48 19 8 185 = true :=
  by decide +kernel

theorem p36_clean54_grid : band33 p36_clean54 p36_clean54Root 56735786518466 54 16 0 7 30 = true :=
  by decide +kernel

theorem upper36 (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (done : Complete G) (bad : ¬ Colourable (marked G)) (eq : Reduction.highCount G = 36)
    (floor : WitnessCore.OrderFloor G 28) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (L : Links G r) (h : Inputs L) (ret : ∀ v, Retains G v (r v)) :
    exc (J G) ≤ 52 ∧ (8 ≤ crossing G → exc (J G) ≤ 46) := by
  have hi := (ceiling36 k cap eq L (fromInputs h stop)).2
  have := support_bound k cap
  have maxSize : supportSize G + 36 ≤ 67 := by omega
  have top : supportSize G ≤ 31 := by omega
  have fl : WitnessCore.OrderFloor G 27 := fun _ w => Nat.le_trans (by decide : 27 ≤ 28) (floor _ w)
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have room : 67 ≤ 3 + 36 + supportSize G := by omega
  have paid := force32_payment k cap stop bad (by omega) fl ex (by omega) nine ten ret
  have d := internal_le_debt k cap
  have debtHi := debt_upper G
  have even := internal_even G
  have := crossing_identity k
  have := full_le_debt k cap
  have large : 8 + exc (J G) ≤ debt G → exc (J G) ≤ 46 := by
    intro b
    apply Int.le_of_not_gt
    intro gt
    have cost := Across.zero_bound (c := p36_e48) (r := r) k cap eq p36_e48Root room
      (by decide +kernel)
    have cut := band33_sound p36_e48_grid size maxSize (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega)
    exact exclude (across_price k cap stop eq L h p36_e48_checked p36_e48_private cost cut)
      (by rw [p36_e48_upper]; decide) paid
  refine ⟨?_,fun c => large (by omega)⟩
  apply Int.le_of_not_gt
  intro gt
  have few : crossing G ≤ 7 := by
    by_contra b
    have := large (by omega)
    omega
  have := small_cut_bounds k cap stop done few
  have small : 30 ≤ supportSize G := by omega
  have ample : 67 ≤ 1 + 36 + supportSize G := by omega
  have cost := Across.zero_bound (c := p36_clean54) (r := r) k cap eq p36_clean54Root ample
    (by decide +kernel)
  have cut := band33_sound p36_clean54_grid small maxSize (by omega) (by omega) (by omega)
    (by omega) (by omega) (by omega)
  exact exclude (clean_price few k cap stop eq L h p36_clean54_checked p36_clean54_private cost cut)
    (by rw [p36_clean54_upper]; decide) paid

private theorem grid :
    (List.range 18).all (fun i =>
        let e := 18 + 2*(i : Int)
        let q := (58:Int)
        (List.range (186-q).toNat).all fun j =>
          let d := q + (j : Int)
          decide (scale * (3 * loss32 e d) - (0 + p36_e18.e*e + p36_e18.debt*d) +
            p36_e18.one - p36_e18Root.xa*e ≤ p36_e18.f.cut)) = true :=
  by decide +kernel

theorem bounds36 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 36) (floor : WitnessCore.OrderFloor G 28)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    exc (J G) ≤ 52 ∧ debt G ≤ 57 ∧ (8 ≤ crossing G → exc (J G) ≤ 46) := by
  have k := f.free
  have cap := f.cap
  have bad := f.bad
  have ex := f.individual
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  obtain ⟨hi,largeCut⟩ := upper36 k cap stop done bad eq floor ex nine ten L h ret
  refine ⟨hi,?_,largeCut⟩
  have := f.top
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have room : 67 ≤ 3 + 36 + supportSize G := by omega
  have lo := f.bottom
  have even := f.even
  have debtHi := debt_upper G
  have paid := force32_payment k cap stop bad (by omega) f.floor ex (by omega) nine ten ret
  apply Int.le_of_not_gt
  intro large
  have cost := Across.zero_bound (c := p36_e18) (r := r) k cap eq p36_e18Root room
    (by decide +kernel)
  have test := grid
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
  have u := test ((exc (J G)-18)/2).toNat (by omega)
  rw [show 18+2*(((exc (J G)-18)/2).toNat : Int) = exc (J G) by omega] at u
  have cut := u (debt G - 58).toNat (by omega)
  rw [show 58+((debt G - 58).toNat : Int) =
    debt G by omega] at cut
  refine exclude (across_price k cap stop eq L h p36_e18_checked p36_e18_private cost ?_)
    (by rw [p36_e18_upper]; decide) paid
  unfold livePrice acrossCost
  rw [show p36_e18.live = 0 by rfl,show p36_e18Root.ai2 = 0 by rfl]
  simp only [Int.natCast_zero,Int.zero_mul,Int.mul_zero,Int.zero_add] at *
  exact cut

theorem debt36 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 36) (floor : WitnessCore.OrderFloor G 28)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) :
    exc (J G) ≤ 52 ∧ debt G ≤ 57 := by
  obtain ⟨hi,db,_⟩ := bounds36 f stop done eq floor nine ten
  exact ⟨hi,db⟩

end Erdos151.Order67.Master
