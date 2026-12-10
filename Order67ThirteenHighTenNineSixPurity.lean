import Order67ThirteenHighTenSevenGradeEightSlots
import Order67NormalForm
import Order67TwelveHighUpperInitial

/-! Direct purity of a (9,6) high when every high has bare degree at most nine. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
theorem thirteen_ten_nine_six_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    {u : Fin 67} (hb : bareDegree G u = 9) (hc : spokes G H u = 6) : PureAt G u := by
  intro x hux
  by_contra hNonbare
  let A := bareRow G u
  have hxA : x ∉ A := fun hx => hNonbare (mem_filter.mp hx).2
  have hMiss (y : Fin 67) (hy : y ∈ A) : ¬ G.Adj x y :=
    fun hxy => (mem_filter.mp hy).2.2 ⟨x, hux.symm, hxy⟩
  have hA9 : A.card = 9 := (bare_row_card u).trans hb
  let J := insert x A
  have hJ : G.IsIndepSet J := indep_insert_of_misses (bare_row_independent u) hMiss
  have hJ10 : J.card = 10 := by
    change (insert x A).card = 10
    rw [card_insert_of_notMem hxA, hA9]
  have huJ : u ∉ J := by
    intro hu
    rcases mem_insert.mp hu with huxEq | huA
    · exact hux.ne huxEq
    · exact (mem_filter.mp huA).2.1.ne rfl
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change (A ∩ H).card + spokes G H u = bareDegree G u at hCut
  have hWidth : (J ∩ H).card ≤ 4 := by
    have hSub : J ∩ H ⊆ insert x (A ∩ H) := by
      intro v hv
      obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
      rcases mem_insert.mp hvJ with rfl | hvA
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (mem_inter.mpr ⟨hvA, hvH⟩)
    exact (card_le_card hSub).trans ((card_insert_le _ _).trans (by omega))
  have hSub : A ⊆ J.filter (Bare G u) := by
    intro y hy
    exact mem_filter.mpr ⟨mem_insert_of_mem hy, (mem_filter.mp hy).2⟩
  have hKeep : A.card ≤ bareContacts G J u := card_le_card hSub
  exact thirteen_ten_ten_impossible hG hNo14 hAlpha hLow hB hJ hJ10 huJ hWidth (by omega)

#print axioms thirteen_ten_nine_six_pure

end Erdos151.Order67.ElevenHighThirteen