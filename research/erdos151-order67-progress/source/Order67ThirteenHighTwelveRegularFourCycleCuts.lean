import Order67ThirteenHighTwelveNoEightNoTenOneLowerFourCycles

/-! In a four-cycle, two independent vertices exhaust one side and see both on the other. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem regular_four_component_full_independent_side
    {G : SimpleGraph (Fin 67)} {P S C X : Finset (Fin 67)}
    (hP : P.card = 12) (hReg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hI : G.IsIndepSet S) (hS6 : S.card = 6)
    (hCP : C ⊆ P) (hClosed : ∀ v ∈ C, ∀ w ∈ P, Bare G v w → w ∈ C) (hC4 : C.card = 4)
    (hXC : X ⊆ C) (hX2 : 2 ≤ X.card) (hXI : ∀ x ∈ X, ∀ y ∈ X, ¬ Bare G x y)
    {v : Fin 67} (hvC : v ∈ C) (hvX : v ∉ X) :
    ∀ x ∈ X, Bare G v x := by
  intro x hxX
  by_contra h
  have hRow := regular_four_component_equal_rows hP hReg hSP hI hS6 hCP hClosed hC4 hvC (hXC hxX) h
  let R := P.filter (Bare G v)
  have hRC : R ⊆ C := fun w hw => hClosed v hvC w (mem_filter.mp hw).1 (mem_filter.mp hw).2
  have hR2 : R.card = 2 := hReg v (hCP hvC)
  have hXSub : insert v X ⊆ C \ R := by
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact mem_sdiff.mpr ⟨hvC, fun h => (mem_filter.mp h).2.1.ne rfl⟩
    · refine mem_sdiff.mpr ⟨hXC hy, ?_⟩
      intro he
      change y ∈ P.filter (Bare G v) at he
      exact hXI x hxX y hy (mem_filter.mp (hRow ▸ he)).2
  have hc := card_le_card hXSub
  rw [card_insert_of_notMem hvX, card_sdiff_of_subset hRC, hR2, hC4] at hc
  omega

#print axioms regular_four_component_full_independent_side
end Erdos151.Order67.RankTwelveCrossing
