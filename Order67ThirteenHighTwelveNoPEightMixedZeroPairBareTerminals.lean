import Order67ThirteenHighTwelveNoPEightMixedZeroPairFiveSelection

/-! Exact single and double probe selections for the final low covering argument. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_zero_pair_bare_single_retention
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8) (hM0 : (noPEightPairMembers G H).card = 0)
    (hab : Bare G a b) (hu : u ∈ noPMixedLeaves G H a) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    a ∈ X → b ∈ X → (∀ x ∈ H, bareDegree G x ≤ 9) →
    (∀ K : EightMixedProbe G H u a, (K.anchors ∩ U).card = 5) →
    ∃ (J : Finset (Fin 67)) (s : Fin 67), s ∈ X ∧ s ≠ a ∧ s ≠ b ∧ a ∈ J ∧ s ∈ J ∧ L b ⊆ J ∧
      (∀ t ∈ X, t ≠ a → t ≠ b → t ≠ s → L t ⊆ J) ∧ (∀ x ∉ H, bareContacts G J x ≤ 2) := by
  intro U X L ha hb hGrade hFive
  obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 ha hu
  obtain ⟨s,hs,hT,_,hKeep⟩ := K.zero_pair_five_selection ctx hH hAlpha hP h8 hM0 hu (hFive K) ha
  obtain ⟨hsa,hsX⟩ := mem_erase.mp hs
  have hsJ := (mem_inter.mp (show s ∈ K.anchors ∩ X from hT.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
  have hsb : s ≠ b := fun h => K.indep K.center_selected (h ▸ hsJ) hab.1.ne hab.1
  have huH := (mem_filter.mp (mem_filter.mp hu).1).1
  have haH := (mem_sdiff.mp ha).1
  have hCap := (K.grade_nine_terminal ctx hAlpha haH (flipBare (mem_filter.mp hu).2)
    (fun x hx => hGrade x (mem_inter.mp hx).2)).2
  exact ⟨K.anchors,s,hsX,hsa,hsb,K.center_selected,hsJ,hKeep b hb hab.1.ne.symm hsb.symm,
    fun t ht hta _ hts => hKeep t ht hta hts,fun l hl => hCap l (fun h => hl (h.symm ▸ huH))⟩

#print axioms rank_twelve_zero_pair_bare_single_retention

open Classical in
theorem rank_twelve_zero_pair_bare_double_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b p u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) (hP : eightTenHighs G H = ∅)
    (h8 : (H.filter fun x => spokes G H x = 8).card = 8) (hM0 : (noPEightPairMembers G H).card = 0)
    (hab : Bare G a b) (hu : u ∈ noPMixedLeaves G H p) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    a ∈ X → b ∈ X → p ∈ X → p ≠ a → p ≠ b →
    (∀ q ∈ X, q ≠ a → q ≠ b → (L q).card = 2) → (∀ x ∈ H, bareDegree G x ≤ 9) →
    ∃ J : Finset (Fin 67), ∃ K : EightMixedProbe G H u p, K.anchors = J ∧ p ∈ J ∧
      (∀ x, x ≠ u → bareContacts G J x ≤ 2) ∧
      (∀ q ∈ X, q ≠ p → q ≠ a → q ≠ b → L q ⊆ J) ∧
      ((a ∈ J ∧ L b ⊆ J) ∨ (b ∈ J ∧ L a ⊆ J) ∨ (L a ⊆ J ∧ L b ⊆ J)) := by
  intro U X L ha hb hp hpa hpb hD hGrade
  obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 hp hu
  obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
  obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
  have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
  have hp2 := hD p hp hpa hpb
  have hup : Bare G u p := flipBare (mem_filter.mp hu).2
  have hCap := (K.grade_nine_terminal ctx hAlpha hpH hup (fun x hx => hGrade x (mem_inter.mp hx).2)).2
  refine ⟨K.anchors,K,rfl,K.center_selected,hCap,?_,?_⟩
  · intro q hq hqp hqa hqb
    exact K.zero_pair_double_keeps_other_doubles ctx hH hAlpha hP h8 hM0 huH hu8 hpH hp8 hup hp2 q hq hqp (hD q hq hqa hqb)
  rcases K.mark_count with hFive | hSix
  · obtain ⟨q,hq,hT,hC,hKeep⟩ := K.zero_pair_five_selection ctx hH hAlpha hP h8 hM0 hu hFive hp
    have hqX := mem_of_mem_erase hq
    have hqJ := (mem_inter.mp (show q ∈ K.anchors ∩ X from hT.symm ▸ mem_insert_of_mem (mem_singleton_self _))).1
    have hSingle : q = a ∨ q = b := by
      by_contra! hn
      have hq2 := hD q hqX hn.1 hn.2
      change (L p).card + (L q).card = 3 at hC
      omega
    rcases hSingle with h | h
    · exact Or.inl ⟨h ▸ hqJ,hKeep b hb hpb.symm (h.symm ▸ hab.1.ne.symm)⟩
    · exact Or.inr (Or.inl ⟨h ▸ hqJ,hKeep a ha hpa.symm (h.symm ▸ hab.1.ne)⟩)
  · exact Or.inr (Or.inr ⟨
      K.six_double_keeps_other_leaves ctx hH hAlpha hP h8 hSix hp2 hpH (mem_sdiff.mp ha).1 hpa,
      K.six_double_keeps_other_leaves ctx hH hAlpha hP h8 hSix hp2 hpH (mem_sdiff.mp hb).1 hpb⟩)

#print axioms rank_twelve_zero_pair_bare_double_terminal
end Erdos151.Order67
