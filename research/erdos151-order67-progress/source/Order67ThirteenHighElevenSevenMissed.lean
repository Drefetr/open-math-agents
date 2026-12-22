import Order67ThirteenHighElevenRetainedLow
import Order67OrdinaryMissedSetTransfer

/-! Seven low spokes admit no independent triple among their common non-neighbours. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open scoped Classical

private theorem independent_anticomplete_union {n : Nat} {G : SimpleGraph (Fin n)}
    {S T : Finset (Fin n)} (hS : G.IsIndepSet S) (hT : G.IsIndepSet T)
    (hX : ∀ v ∈ S, ∀ z ∈ T, ¬ G.Adj v z) : G.IsIndepSet (↑(S ∪ T) : Set (Fin n)) := by
  intro x hx y hy hne he
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hS hx hy hne he
  · exact hX x hx y hy he
  · exact hX y hy x hx he.symm
  · exact hT hx hy hne he

variable {G : Graph} {H S D : Finset (Fin 67)} {x : Fin 67}

theorem seven_missed (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (xh : x∈H) (size : S.card=7)
    (low : ∀ v∈S, Bare G x v ∧ v∉H) (hd : Disjoint S D)
    (hx : ∀ v∈S, ∀ z∈D, ¬ G.Adj v z) : D.card≤8 := by
  have hG := c.fourFree
  have hS : G.IsIndepSet S := (TwelveHighUpper.bare_row_independent (G:=G) x).mono
    (show S⊆ManyHigh.bareRow G x from fun v hv => mem_filter.mpr ⟨mem_univ _,(low v hv).1⟩)
  apply card_le_eight_of_triangle_free_on (G := Gᶜ) ramseyThreeFourOnNine (by simpa using hG)
  intro T hTD hTri
  have hI : G.IsIndepSet T := by simpa only [isClique_compl] using hTri.1
  have hTD' : T ⊆ D := coe_subset.mp hTD
  have ind := independent_anticomplete_union hS hI (fun v hv z hz => hx v hv z (hTD' hz))
  have n : (S∪T).card=10 := by rw [card_union_of_disjoint (hd.mono_right hTD'),size,hTri.2]
  have cap := (ten_low_cap c hH ha cut ind n xh).1
  have b : S.card≤bareContacts G ((S∪T) \ H) x := by
    apply card_le_card
    intro v hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hv,(low v hv).2⟩,(low v hv).1⟩
  omega

#print axioms seven_missed
end Erdos151.Order67.ElevenSlack
