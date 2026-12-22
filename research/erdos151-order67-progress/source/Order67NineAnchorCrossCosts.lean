import Order67NineAnchorPhysicalBudget
import Order67TenAnchorSizeTwoPairs

/-! Ordinary unique vertices increase the nine-anchor cross-edge cost. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

/-- The extra cross-edge lower bound from a nonempty ordinary unique fiber. -/
def nineAnchorUniqueCross (z p q : Nat) : Nat :=
  if q = 0 then 0 else
    match p with
    | 1 => z - 22
    | 2 => z - 12
    | 3 => z - (if q = 2 then 5 else 6)
    | 4 => z - 2
    | _ => 0

/-- Cross cost after both the baseline and ordinary unique-fiber checks. -/
def nineAnchorConditionedCross (z p q : Nat) : Nat :=
  max (nineAnchorBaselineCross z p) (nineAnchorUniqueCross z p q)

open Classical in
theorem nine_anchor_actual_conditioned_cross {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 9) (ha : a ∈ I) :
    let R := residue (G := G) I
    let p := (privateGroup (G := G) I a).card
    let q := (ordinaryUnique (G := G) I R a).card
    nineAnchorConditionedCross R.card p q ≤ crossContacts (G := G) I R a := by
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let U := ordinaryUnique (G := G) I R a
  let cross := crossContacts (G := G) I R a
  obtain ⟨hP, hBase⟩ := nine_anchor_actual_baseline_cross hG hNo14 hI hSize ha
  change P.card ≤ 5 at hP
  change nineAnchorConditionedCross R.card P.card U.card ≤ cross
  refine max_le hBase ?_
  by_cases hQ0 : U.card = 0
  · simp [nineAnchorUniqueCross, hQ0]
  obtain ⟨x, hx⟩ := card_pos.mp (Nat.pos_of_ne_zero hQ0)
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  obtain ⟨hCard, hBare, hRemain⟩ := local_anchor_untouched_unique_split hNo14 hI ha hx
  change T.card = W.card + B.card + 1 at hCard
  change P.card + B.card + I.card ≤ 14 at hBare
  have hCost := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + cross at hCost
  have hInd (J : Finset (Fin 67)) (hJ : J ⊆ W) (hJInd : G.IsIndepSet J) :
      P.card + J.card ≤ 4 := by
    have h := hRemain J hJ hJInd
    change P.card + J.card + I.card ≤ 13 at h
    omega
  interval_cases hP' : P.card <;> simp only [nineAnchorUniqueCross, if_neg hQ0]
  · exact Nat.zero_le _
  · exact nine_anchor_one_private_unique_cross hG hNo14 hI hSize ha hP' hx
  · have hW : W.card ≤ 8 := card_le_eight_of_independent_two hG
      (fun J hJ hJInd => by have h := hInd J hJ hJInd; omega)
    omega
  · by_cases hQ2 : U.card = 2
    · rw [if_pos hQ2]
      have hOther : (U.erase x).card = 1 := by rw [card_erase_of_mem hx, hQ2]
      obtain ⟨y, hy⟩ := card_pos.mp (show 0 < (U.erase x).card by omega)
      exact local_anchor_two_uniques_cross_cost_of_near_saturation hG hNo14 hI hLocal ha
        (by change P.card + I.card = 12; omega) hx (mem_of_mem_erase hy) (mem_erase.mp hy).1.symm
    · rw [if_neg hQ2]
      have hW : W.card ≤ 3 := card_le_three_of_independent_one hG
        (fun J hJ hJInd => by have h := hInd J hJ hJInd; omega)
      omega
  · have hW : W.card = 0 := by
      by_contra! hPositive
      obtain ⟨y, hy⟩ := card_pos.mp (Nat.pos_of_ne_zero hPositive)
      have h := hInd {y} (singleton_subset_iff.mpr hy) (by simp)
      rw [card_singleton] at h
      omega
    omega
  · exact Nat.zero_le _

end Erdos151.Order67
