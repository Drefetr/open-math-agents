import Order67ThirteenHighTwelveNoEightMarkedFourSeventeen

/-! Exact singleton crossing in the three-(10,5), one-(9,7) local ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_seven_local_ten_a_unique_singleton
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card = 4) (hKeep : (bareRow G v ∩ H) ⊆ I)
    (hRet : 6 ≤ bareContacts G (I \ H) v) (hTotal : 8 ≤ bareContacts G I v)
    (haI : a ∈ I) (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    ((H \ (I ∩ H)).filter (fun y => bareContacts G (I ∩ H) y = 1)).card = 1 := by
  let T := I ∩ H
  let P := T.filter (fun x => bareDegree G x = 10)
  let Z := T \ P
  have hProfile := rank_twelve_no_eight_nine_seven_local_ten_remaining_profile c hH hAlpha hSpokes
    hvH hv9 hv7 hI hLocal hI10 hWidth hKeep hRet hTotal
  have hP3 : P.card = 3 := hProfile.1
  have haT : a ∈ T := mem_inter.mpr ⟨ haI, haH ⟩
  have haZ : a ∈ Z := by
    apply mem_sdiff.mpr
    refine ⟨ haT, ?_ ⟩
    simp [P, ha9]
  have hZ1 : Z.card = 1 := by
    change (T \ P).card = 1
    rw [card_sdiff_of_subset (filter_subset _ _), hP3, hWidth]
  have hZeq : Z = {a} := (eq_of_subset_of_card_le (singleton_subset_iff.mpr haZ) (by simp [hZ1])).symm
  have hTH : T ⊆ H := inter_subset_right
  have hTind : G.IsIndepSet T := by
    intro x hx y hy hxy
    exact hI (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy
  have hEach : ∀ x ∈ T, bareContacts G H x = 2 + (if x ∈ P then 3 else 0) := by
    intro x hx
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    have hHigh : bareContacts G H x = (bareRow G x ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext z
      simp only [mem_filter, mem_inter, mem_univ, true_and]
      tauto
    by_cases hxP : x ∈ P
    . have hx10 := (mem_filter.mp hxP).2
      have hx5 := hProfile.2.1 x hxP
      simp [hxP]
      omega
    . have hxZ : x ∈ Z := mem_sdiff.mpr ⟨ hx, hxP ⟩
      rw [hZeq] at hxZ
      have hxa : x = a := by simpa using hxZ
      subst x
      simp [hxP]
      omega
  change T.card = 4 at hWidth
  have hSum : (∑ x ∈ T, bareContacts G H x) = 17 := by
    calc
      _ = ∑ x ∈ T, (2 + (if x ∈ P then 3 else 0)) := sum_congr rfl hEach
      _ = (∑ _x ∈ T, (2 : Nat)) + ∑ x ∈ T, (if x ∈ P then 3 else 0) := sum_add_distrib
      _ = 17 := by
        have he : T.filter (fun x => x ∈ P) = P := by ext x; simp [P, and_assoc]
        rw [← sum_filter, he]
        simp [hWidth, hP3]
  have hCenter : bareContacts G T v = 2 := by
    have he : T.filter (Bare G v) = bareRow G v ∩ H := by
      ext x
      simp only [T, mem_filter, mem_inter, bareRow, mem_univ, true_and]
      constructor
      . intro hx; exact ⟨ hx.2, hx.1.2 ⟩
      . intro hx
        exact ⟨ ⟨ hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hx.1 ⟩, hx.2 ⟩), hx.2 ⟩, hx.1 ⟩
    unfold bareContacts
    rw [he]
    have hc := (bare_row_cut (G := G) (H := H) v).1
    omega
  have hCross : ∀ y ∈ H \ T, 1 ≤ bareContacts G T y ∧ bareContacts G T y ≤ 2 := by
    intro y hy
    have hyH := (mem_sdiff.mp hy).1
    have hyT := (mem_sdiff.mp hy).2
    have hyI : y ∉ I := fun hyI => hyT (mem_inter.mpr ⟨ hyI, hyH ⟩)
    by_cases he : y = v
    . subst y; omega
    . have hc := rank_twelve_no_eight_nine_seven_local_ten_crossing_budget c hH hAlpha hSpokes
        hvH hI hLocal hI10 hWidth hRet hTotal hyH hyI he
      change 1 ≤ bareContacts G T y ∧ bareContacts G T y ≤ 2
      exact ⟨ hc.1, hc.2.1 ⟩
  exact rank_twelve_marked_four_seventeen_crossings_unique_singleton hH hWidth hTH hTind hSum hCross

#print axioms rank_twelve_no_eight_nine_seven_local_ten_a_unique_singleton
end Erdos151.Order67
