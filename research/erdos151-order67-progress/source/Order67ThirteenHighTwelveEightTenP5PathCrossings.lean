import Order67ThirteenHighTwelveEightTenP5Endpoints
import Order67ThirteenHighTwelveEightSpokesCrossing

/-! Each of the five path vertices has a bare contact in the first isolate's low row. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenP5Frame G H}

theorem IsolateFrame.path_crossings (p : f.IsolateFrame)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) :
    ∀ i : Fin 5, ∃ l ∈ bareRow G p.first \ H, Bare G (f.vertex i) l := by
  classical
  have hBSub : p.twinMates ⊆ H \ eightTenHighs G H := filter_subset _ _
  have hP (i : Fin 5) := f.path_vertex_family i
  have hPH : eightTenHighs G H ⊆ H := filter_subset _ _
  have hPure (i : Fin 5) : PureAt G (f.vertex i) := by
    obtain ⟨hxH,hx8,hx10⟩ := mem_filter.mp (hP i)
    exact rank_twelve_eight_ten_pure ctx hH hAlpha hxH hx10 hx8
  have hMiss (i : Fin 5) (a : Fin 67) (ha : a ∈ p.twinMates) : ¬ G.Adj (f.vertex i) a := by
    intro hxa
    have haX := hBSub ha
    have hb := hPure i a hxa
    by_cases hi : 0 < i.val ∧ i.val < 4
    · exact f.path_interior_misses_exterior hi haX hb
    · have hi5 := i.isLt
      have hEnd : i = 0 ∨ i = 4 := by
        rcases (show i.val = 0 ∨ i.val = 4 by omega) with hi' | hi'
        · exact Or.inl (Fin.ext hi')
        · exact Or.inr (Fin.ext hi')
      have haR : a ∈ exteriorRow (H := H) (G := G) (f.vertex i) := mem_filter.mpr ⟨haX,hb⟩
      exact Finset.disjoint_left.mp p.disjoint_pairs ha (p.endpoints_use_single_mates ctx hH hAlpha i hEnd haR)
  have hDistinct (i : Fin 5) (a : Fin 67) (ha : a ∈ p.twinMates) : f.vertex i ≠ a := fun h =>
    (mem_sdiff.mp (hBSub ha)).2 (h ▸ hP i)
  obtain ⟨hvH,hv8,_⟩ := mem_filter.mp (mem_sdiff.mp p.first_mem).1
  obtain ⟨a,b,hab,hAB⟩ := card_eq_two.mp p.mate_cards.1
  have ha : a ∈ p.twinMates := by rw [hAB]; exact mem_insert_self _ _
  have hb : b ∈ p.twinMates := by rw [hAB]; simp
  intro i
  obtain ⟨l,hl,hxl⟩ := rank_twelve_eight_spokes_other_high_meets_low_row ctx hH hAlpha hvH hv8
    (mem_sdiff.mp (hBSub ha)).1 (mem_sdiff.mp (hBSub hb)).1 (hPH (hP i)) hab
    (hDistinct i a ha) (hDistinct i b hb) (mem_filter.mp ha).2 (mem_filter.mp hb).2
    (hMiss i a ha) (hMiss i b hb)
  exact ⟨l,hl,hPure i l hxl⟩

#print axioms IsolateFrame.path_crossings
end Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame
