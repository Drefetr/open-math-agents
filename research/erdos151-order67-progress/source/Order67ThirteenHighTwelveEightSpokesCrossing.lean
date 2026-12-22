import Order67ThirteenHighTwelveEightSpokesElevenImpossible
import Order67ThirteenHighTwelveEightTenPure

/-! Two bare high neighbors of a leaf force any independent third high into the low row. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (bare_row_independent)

open Classical in
theorem rank_twelve_eight_spokes_other_high_meets_low_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v a b x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hv : v ∈ H) (hv8 : spokes G H v = 8) (ha : a ∈ H) (hb : b ∈ H) (hx : x ∈ H)
    (hab : a ≠ b) (hxa : x ≠ a) (hxb : x ≠ b)
    (hva : Bare G v a) (hvb : Bare G v b) (hnxa : ¬ G.Adj x a) (hnxb : ¬ G.Adj x b) :
    ∃ l ∈ bareRow G v \ H, G.Adj x l := by
  let C := bareRow G v \ H
  have hC8 : C.card = 8 := by
    have hEq : C = (lows H).filter (Bare G v) := by ext l; simp [C,bareRow,lows,and_comm]
    rw [hEq]
    exact hv8
  have hCInd : G.IsIndepSet C := (bare_row_independent (G := G) v).mono (coe_subset.mpr sdiff_subset)
  have hMiss (z : Fin 67) (hvz : Bare G v z) : ∀ l ∈ C, ¬ G.Adj z l := fun l hl hzl =>
    (mem_filter.mp (mem_sdiff.mp hl).1).2.2 ⟨z,hvz.1.symm,hzl⟩
  have hNotBA : ¬ G.Adj b a := fun h => hvb.2 ⟨a,hva.1.symm,h.symm⟩
  let D := insert a C
  let E := insert b D
  have hD : G.IsIndepSet D := indep_insert_of_misses hCInd (hMiss a hva)
  have hE : G.IsIndepSet E := indep_insert_of_misses hD fun y hy => by
    rcases mem_insert.mp hy with rfl | hy
    · exact hNotBA
    · exact hMiss b hvb y hy
  by_contra hn
  let I := insert x E
  have hI : G.IsIndepSet I := indep_insert_of_misses hE fun y hy => by
    rcases mem_insert.mp hy with rfl | hy
    · exact hnxb
    rcases mem_insert.mp hy with rfl | hy
    · exact hnxa
    · exact fun hyx => hn ⟨y,hy,hyx⟩
  have hf (y : Fin 67) (hy : y ∈ H) : y ∉ C := fun h => (mem_sdiff.mp h).2 hy
  have haN : a ∉ C := hf a ha
  have hbN : b ∉ D := fun h => (mem_insert.mp h).elim hab.symm (hf b hb)
  have hxN : x ∉ E := fun h => (mem_insert.mp h).elim hxb (fun h => (mem_insert.mp h).elim hxa (hf x hx))
  have h11 : I.card = 11 := by
    change (insert x E).card = _
    rw [card_insert_of_notMem hxN,show E = insert b D from rfl,card_insert_of_notMem hbN,
      show D = insert a C from rfl,card_insert_of_notMem haN,hC8]
  have hLo := card_le_card (show C ⊆ (I \ H).filter (Bare G v) from fun l hl =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hl)),(mem_sdiff.mp hl).2⟩,
      (mem_filter.mp (mem_sdiff.mp hl).1).2⟩)
  change C.card ≤ bareContacts G (I \ H) v at hLo
  rw [hC8] at hLo
  exact rank_twelve_eleven_with_eight_low_spokes_impossible ctx hH hAlpha hv hI h11 hLo

#print axioms rank_twelve_eight_spokes_other_high_meets_low_row
end Erdos151.Order67
