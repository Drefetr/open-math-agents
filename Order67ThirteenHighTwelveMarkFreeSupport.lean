import Order67ThirteenHighTwelveFourMarksGrade

/-! All highs of a mark-free eleven survive the unique enlargement. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem four_marks_eleven_old_highs_survive (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (h : Conclusion G H) (hI : G.IsIndepSet I)
    (e : LocalEndpoint.Endpoint G H I) (hm : 4 ≤ e.marks.card)
    (hn : I.card = 11) (hFree : I ∩ e.marks = ∅) :
    I ∩ H ⊆ e.J ∧ ∀ x ∈ I ∩ H, spokes G H x = 7 := by
  have hIso (x : Fin 67) (hx : x ∈ H) (hs : spokes G H x = 8) : bareContacts G H x = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 x hx hs).1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1))
  obtain ⟨_,h12,hs,hk,hd,_⟩ := e.mark_free_eleven_terminal ctx hH hAlpha hIso hm hn hFree
  have hGain : (e.J ∩ e.marks).card + ((I ∩ e.marks) \ e.J).card = (I ∩ e.marks).card + 2 * e.steps := by
    simp only [hFree,empty_sdiff,card_empty,Nat.zero_add,Nat.add_zero,hs]
    exact hk
  have hAdded := (enlargement_chain_of_saturated_high_gain e.chain.toEnlargementChain hGain).2.2
  have hKeep : I ∩ H ⊆ e.J := by
    intro x hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
    by_contra hxJ
    have hIns : G.IsIndepSet (insert x e.J : Finset (Fin 67)) := by
      apply indep_insert_of_misses e.independent
      intro y hy hxy
      by_cases hyI : y ∈ I
      · exact hI hxI hyI hxy.ne hxy
      · have hyM := hAdded (mem_sdiff.mpr ⟨hy,hyI⟩)
        exact (h.1 y (mem_filter.mp hyM).1 (mem_filter.mp hyM).2).1 x hxH hxy.symm
    have hLimit : (insert x e.J).card ≤ G.indepNum := hIns.card_le_indepNum
    rw [card_insert_of_notMem hxJ,h12,hAlpha] at hLimit
    omega
  refine ⟨hKeep,?_⟩
  intro x hx
  have hxH := (mem_inter.mp hx).2
  have hD := single_le_sum (s := e.J ∩ H) (f := fun y => 7 - spokes G H y)
    (fun y _ => Nat.zero_le _) (mem_inter.mpr ⟨hKeep hx,hxH⟩)
  change 7 - spokes G H x ≤ e.deficit at hD
  have hCap := ctx.spokesCap x hxH
  have hNot : spokes G H x ≠ 8 := by
    intro h8
    have he : x ∈ I ∩ e.marks := mem_inter.mpr ⟨(mem_inter.mp hx).1,mem_filter.mpr ⟨hxH,h8⟩⟩
    simp [hFree] at he
  omega

#print axioms four_marks_eleven_old_highs_survive
end Erdos151.Order67.AfterIsolation
