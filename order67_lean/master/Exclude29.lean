import order67_lean.master.Slices29
import order67_lean.master.Special40
import order67_lean.master.Short29
import order67_lean.master.Signing
import order67_lean.selection32.ReducedFloors

/-! The ordinary branch of the 29-high comparison. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices LiveDeletion ComparisonFloors
variable {G : Host}

private theorem terminal29 (cap : Cap G) (nine : Selection32.Nine34) (ten : Ten)
    {j : Nat} {P : Set67} (c : Colourable (inherited G P)) (sz : count P + j = 67)
    (lo : 1 ≤ j) (hi : j ≤ 9) :
    1336 ≤ residual G P + 56*(j : Int) - 16 := by
  have scan : (List.range 9).all (fun n =>
      decide (1336 ≤ 4*(val strong13 (67-(n+1)) : Int) + 56*((n : Int)+1) - 16)) = true :=
    by decide +kernel
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  rw [Nat.succ_eq_add_one] at sz ⊢
  have := of_decide_eq_true (List.all_eq_true.mp scan n (List.mem_range.mpr (by omega)))
  obtain ⟨_,good⟩ := c
  have := payment_floor nine ten cap sz (Trim.untrimmed good)
  unfold residual
  omega

theorem exclude29_ordinary (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (bad : ¬ Colourable (marked G)) (eq : highCount G = 29)
    (fl : WitnessCore.OrderFloor G 27) (ex : ∀ Q, Witness G Q → 18 ≤ exc Q)
    (lo : 18 ≤ exc (J G)) (hi : exc (J G) ≤ 88)
    (outside : ¬ ((exc (J G) = 18 ∨ exc (J G) = 28) ∧ debt G ≤ 34))
    (nine : Selection32.Nine34) (ten : Ten)
    {r : V → Nat} (L : Links G r) (src : Inputs L) (ret : ∀ x, Retains G x (r x)) : False := by
  let U : Set67 := fun _ => True
  have start : ¬ Colourable (inherited G U) :=
    fun h => bad (h.mono (fun _ _ e => ⟨e,trivial,trivial⟩))
  have sz : count U = 67 := count_all _
  have t : count (WitnessCore.live G U) = supportSize G := by
    unfold U
    rw [WitnessCore.live_all]
    rfl
  have e : energy G U = exc (J G) := by
    unfold energy U
    rw [WitnessCore.live_all]
    rfl
  have d : liveDebt G U = debt G := debt_root _
  obtain ⟨Q,w,_⟩ := WitnessCore.noncolourable_inherited_iff.mp start
  have szQ := Nat.le_trans (fl Q w) (WitnessCore.order_le_supportSize w)
  have top := support_bound k cap
  have := debt_upper G
  have := debt_energy k cap U
  have close {z : Int} (p : price29 (supportSize G) (exc (J G)) (debt G) z = true)
      (paid : 1336 ≤ residual G U + z) : False := by
    have zero := saving_zero stop ret
    unfold Trim.saving at zero
    unfold residual U at paid
    rw [mass_univ,mass_univ] at paid
    exact price29_false k cap eq L src (by omega) p
  rcases slices29 (t := supportSize G) (e := exc (J G)) (d := debt G)
    (by omega) (by omega) lo hi (internal_even G) (by omega) (by omega) outside with
    ⟨z,route,p⟩ | ⟨n,u,p⟩ | ⟨n,a,b,p⟩
  · rw [← e,← d,← t] at route
    obtain ⟨j,S,c,len,jlo,jhi,row⟩ :=
      ordinary_suffix k cap fl ex start (by omega) (by omega) route
    have := terminal29 cap nine ten c (by omega) jlo (by omega)
    exact close p (by omega)
  · obtain ⟨j,S,c,len,jlo,jhi,row⟩ := short29 k cap bad fl ex (by omega) u
    have := terminal29 cap nine ten c len jlo (by omega)
    apply close p
    unfold U
    omega
  · obtain ⟨j,S,c,len,jlo,jhi,row⟩ := special40 k cap bad fl ex (by omega) a b
    have := terminal29 cap nine ten c len jlo (by omega)
    apply close p
    unfold U
    omega

end Erdos151.Order67.Master
