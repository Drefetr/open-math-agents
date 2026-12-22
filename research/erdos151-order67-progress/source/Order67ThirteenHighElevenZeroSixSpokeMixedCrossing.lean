import Order67ThirteenHighElevenZeroSixSpokeSaturatedMax
import Order67ThirteenHighElevenZeroSixSpokeMixedSupport

/-! Crossing capacities for the two maximum-eleven high supports. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_six_spoke_mixed_maximum_crossing_bounds
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hNo : ∀ x ∈ H, bareDegree G x = 9 → spokes G H x ≤ 5)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) :
    let S := I ∩ H
    let W := H \ I
    let P := S.filter (fun x => bareDegree G x = 8 ∧ spokes G H x = 6)
    (∀ w ∈ W, 2 ≤ bareContacts G S w) ∧
    ((S.card = 6 ∧ P.card = 5 ∧ (∀ w ∈ W, bareContacts G S w = 2)) ∨
     (S.card = 7 ∧ (∀ w ∈ W, bareContacts G S w ≤ 4) ∧
       2 * P.card ≤ (∑ w ∈ W, bareContacts G S w) ∧
       (∑ w ∈ W, bareContacts G S w) ≤ 14 ∧
       (∑ w ∈ W, bareContacts G S w) ≤ 7 + P.card)) := by
  intro S W P
  let Y := S.filter (fun x => bareDegree G x = 9)
  let E := ∑ x ∈ univ \ I, (bareContacts G I x - 2)
  have hDom := rank_eleven_six_spoke_no_nine_six_maximum_dominates_highs c hH hAlpha hSp hGrade hNo hI hI11
  refine ⟨hDom,?_⟩
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + E at hRaw
  have hf : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hb := c.raw_partition_bound I
  change _ ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hb
  have hHi (x : Fin 67) (hx : x ∈ S) : bareDegree G x ≤ 8 + (if x ∈ Y then 1 else 0) := by
    have hg := hGrade x (mem_inter.mp hx).2
    by_cases h9 : bareDegree G x = 9
    · simp [Y,hx,h9]
    simp [Y,h9]
    omega
  have hHiSum := sum_le_sum hHi
  have he : S.filter (fun x => x ∈ Y) = Y := by ext x; simp [Y]
  rw [sum_add_distrib,←sum_filter,he,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hHiSum
  have hPoint (w : Fin 67) (hw : w ∈ W) : bareContacts G S w ≤ 2 + E := by
    have hwi := (mem_sdiff.mp hw).2
    have hSub : bareContacts G S w ≤ bareContacts G I w :=
      card_le_card (filter_subset_filter _ (inter_subset_left : S ⊆ I))
    have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ w,hwi⟩)
    change bareContacts G I w - 2 ≤ E at hEx
    omega
  rcases (rank_eleven_six_spoke_no_nine_six_maximum_profile c hH hAlpha hSp hGrade hNo hI hI11).2 with
    ⟨h6,hY1,hP5⟩ | ⟨h7,hY0,hSix⟩
  · change S.card = 6 at h6
    change Y.card = 1 at hY1
    have hE : E = 0 := by omega
    exact Or.inl ⟨h6,hP5,fun w hw => le_antisymm (by have := hPoint w hw; omega) (hDom w hw)⟩
  · change S.card = 7 at h7
    change Y.card = 0 at hY0
    have hE : E ≤ 2 := by omega
    refine Or.inr ⟨h7,fun w hw => by have := hPoint w hw; omega,?_⟩
    have hCuts (x : Fin 67) (hx : x ∈ S) : bareContacts G W x + spokes G H x = bareDegree G x := by
      have hEq : H.filter (Bare G x) = W.filter (Bare G x) := by
        ext y
        simp only [W,mem_filter,mem_sdiff]
        constructor
        · rintro ⟨hyH,hyB⟩
          exact ⟨⟨hyH,fun hyI => hI (mem_inter.mp hx).1 hyI hyB.1.ne hyB.1⟩,hyB⟩
        · rintro ⟨⟨hyH,_⟩,hyB⟩
          exact ⟨hyH,hyB⟩
      obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) x
      rw [h2] at h1
      change (H.filter (Bare G x)).card + _ = _ at h1
      rw [hEq] at h1
      exact h1
    have hRow (x : Fin 67) (hx : x ∈ S) : bareContacts G W x ≤ 1 + (if x ∈ P then 1 else 0) := by
      have hcut := hCuts x hx
      have hs := hSix x hx
      have hb := hGrade x (mem_inter.mp hx).2
      have hn9 : bareDegree G x ≠ 9 := fun h => (by omega : ¬ 0 < Y.card)
        (card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,h⟩⟩)
      by_cases hb8 : bareDegree G x = 8
      · have hm : x ∈ P := mem_filter.mpr ⟨hx,hb8,hs⟩
        simp [hm]
        omega
      · have hm : x ∉ P := fun h => hb8 (mem_filter.mp h).2.1
        simp [hm]
        omega
    have hUpper := sum_le_sum hRow
    have hF : S.filter (fun x => x ∈ P) = P := by ext x; simp [P]
    rw [sum_add_distrib,←sum_filter,hF,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,mul_one] at hUpper
    have hP : P ⊆ S := filter_subset _ _
    have hPL := sum_le_sum (s := P) (f := fun _ => (2 : ℕ)) (g := bareContacts G W)
      (fun x hx => by
        have hcut := hCuts x (hP hx)
        obtain ⟨_,hx8,hx6⟩ := mem_filter.mp hx
        omega)
    rw [sum_const,smul_eq_mul] at hPL
    have hPL' := sum_le_sum_of_subset_of_nonneg hP (f := bareContacts G W) (fun _ _ _ => Nat.zero_le _)
    have hSwap := sum_bareContacts_comm (G := G) S W
    have hPS := card_le_card hP
    omega

#print axioms rank_eleven_six_spoke_mixed_maximum_crossing_bounds
end Erdos151.Order67
