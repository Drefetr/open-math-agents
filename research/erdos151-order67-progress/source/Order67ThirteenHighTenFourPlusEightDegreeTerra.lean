import Order67ThirteenHighTenFiveOverlap

/-! Complementary two-subsets bound degrees in the four-plus-eight high cut. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem four_plus_eight_exterior_degree_le_four {G : SimpleGraph (Fin 67)}
    {H P U : Finset (Fin 67)} {u v : Fin 67}
    (hP : P⊆H) (hU : U⊆H) (huH : u∈H) (huU : u∉U)
    (hCover : H⊆P∪insert u U) (hPc : P.card=4)
    (huP : ∀ p∈P,Bare G u p)
    (hTwo : ∀ z∈U,bareContacts G P z=2)
    (hPair : ∀ a∈P,∀ b∈P,a≠b → ((H.filter (Bare G a))∩(H.filter (Bare G b))).card≤3)
    (hv : v∈U) : bareContacts G H v≤4 := by
  let C := P.filter (Bare G v)
  let R := P \ C
  have hCc : C.card=2 := hTwo v hv
  have hRc : R.card=2 := by
    dsimp [R]
    rw [card_sdiff_of_subset (filter_subset _ _),hPc,hCc]
  obtain ⟨a,b,hab,hRab⟩ := card_eq_two.mp hRc
  have haR : a∈R := by rw [hRab]; simp
  have hbR : b∈R := by rw [hRab]; simp
  have haP : a∈P := (mem_sdiff.mp haR).1
  have hbP : b∈P := (mem_sdiff.mp hbR).1
  have hVC : ¬ Bare G v u := by
    intro h
    obtain ⟨p,hpC⟩ := card_pos.mp (show 0<C.card by omega)
    have hpP := (mem_filter.mp hpC).1
    have hvp := (mem_filter.mp hpC).2
    exact (huP p hpP).2 ⟨v,h.1,hvp.1⟩
  have hPairCap := hPair a haP b hbP hab
  let N := U.filter (Bare G v)
  have hNS : insert u N ⊆ (H.filter (Bare G a))∩(H.filter (Bare G b)) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz
    · exact mem_inter.mpr ⟨mem_filter.mpr ⟨huH,RankTwelveCrossing.flipBare (huP a haP)⟩,
        mem_filter.mpr ⟨huH,RankTwelveCrossing.flipBare (huP b hbP)⟩⟩
    · obtain ⟨hzU,hvz⟩ := mem_filter.mp hz
      let Cz := P.filter (Bare G z)
      have hzSub : Cz⊆R := by
        intro p hp
        obtain ⟨hpP,hzp⟩ := mem_filter.mp hp
        refine mem_sdiff.mpr ⟨hpP,?_⟩
        intro hpC
        have hvp := (mem_filter.mp hpC).2
        exact hvz.2 ⟨p,hvp.1.symm,hzp.1.symm⟩
      have hzCard : Cz.card=2 := hTwo z hzU
      have hzEq : Cz=R := eq_of_subset_of_card_le hzSub (by omega)
      have haz : Bare G a z := RankTwelveCrossing.flipBare ((mem_filter.mp (hzEq ▸ haR)).2)
      have hbz : Bare G b z := RankTwelveCrossing.flipBare ((mem_filter.mp (hzEq ▸ hbR)).2)
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨hU hzU,haz⟩,mem_filter.mpr ⟨hU hzU,hbz⟩⟩
  have huN : u∉N := fun h => huU (mem_filter.mp h).1
  have hNcap := card_le_card hNS
  rw [card_insert_of_notMem huN] at hNcap
  have hN2 : N.card≤2 := by omega
  have hSub : H.filter (Bare G v)⊆C∪N := by
    intro z hz
    obtain ⟨hzH,hvz⟩ := mem_filter.mp hz
    have hc := hCover hzH
    rcases mem_union.mp hc with hzP | hzU
    · exact mem_union_left _ (mem_filter.mpr ⟨hzP,hvz⟩)
    · rcases mem_insert.mp hzU with rfl | hzU
      · exact False.elim (hVC hvz)
      · exact mem_union_right _ (mem_filter.mpr ⟨hzU,hvz⟩)
  have h := (card_le_card hSub).trans (card_union_le _ _)
  change (H.filter (Bare G v)).card≤4
  omega

#print axioms four_plus_eight_exterior_degree_le_four
end Erdos151.Order67.RankTenJoint
