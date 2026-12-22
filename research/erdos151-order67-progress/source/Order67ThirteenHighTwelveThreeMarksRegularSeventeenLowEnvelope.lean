import Order67ThirteenHighTwelveThreeMarksFourSupportsSeventeenLow
import Order67ThirteenHighTwelveEightHighDisjointSafeLowBound

/-! The actual seventeen-low cut has the ordinary independence and safe-set bounds. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem three_marks_regular_seventeen_low_envelope
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : TwelveHighUpper.eightTenHighs G H = ∅) (h : Conclusion G H)
    (hm : (H.filter fun z => spokes G H z = 8).card = 3)
    (hRows : ∀ z ∈ H, spokes G H z ≠ 8 → bareDegree G z = 9 ∧ spokes G H z = 7) :
    ∃ S X D : Finset (Fin 67), S ⊆ H ∧ G.IsIndepSet S ∧ S.card = 8 ∧
      H.filter (fun z => spokes G H z = 8) ⊆ S ∧ X ⊆ H \ S ∧ X.card = 3 ∧
      (∀ x ∈ X, ∃ e : Endpoint G H (bareRow G x), x ∉ e.J ∧
        e.J.card = 12 ∧ e.width = 8 ∧ e.markCount = 3 ∧ e.retainedLow x = 4 ∧
        (∑ y ∈ (H \ e.J).erase x, e.retainedLow y) + e.lowExcess ≤ 1 ∧ e.J ∩ H = S) ∧
      D = (lows H).filter (fun l => bareContacts G S l = 0) ∧ 17 ≤ D.card ∧
      (∀ l ∈ D, ∀ y ∈ S, ¬ G.Adj y l) ∧
      (∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4) ∧
      ∀ T ⊆ D, Safe G T → T.card ≤ 5 := by
  obtain ⟨S,X,hXsub,hXcard,hRoot,h17,hOrd⟩ :=
    three_marks_regular_seventeen_low ctx hH hAlpha hP h hm hRows
  let D := (lows H).filter fun l => bareContacts G S l = 0
  obtain ⟨x,hx⟩ := card_pos.mp (by omega : 0 < X.card)
  obtain ⟨e,_,_,hw,hk,_,_,heq⟩ := hRoot x hx
  have hSsub : S ⊆ H := by rw [← heq]; exact inter_subset_right
  have hScard : S.card = 8 := by rw [← heq]; exact hw
  have hSind : G.IsIndepSet S := by
    rw [← heq]
    intro a ha b hb hab hadj
    exact e.independent (mem_inter.mp ha).1 (mem_inter.mp hb).1 hab hadj
  have hEm : e.marks.card = 3 := hm
  have hAllMarks : e.marks ⊆ e.J := by
    have hh := card_sdiff_add_card_inter e.marks e.J
    rw [inter_comm] at hh
    change (e.marks \ e.J).card + e.markCount = e.marks.card at hh
    have hz : (e.marks \ e.J).card = 0 := by omega
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hz)
  have hMarks : H.filter (fun z => spokes G H z = 8) ⊆ S := by
    intro z hz
    rw [← heq]
    exact mem_inter.mpr ⟨hAllMarks hz,(mem_filter.mp hz).1⟩
  have hDsub : D ⊆ lows H := filter_subset _ _
  have hDis : Disjoint S D := Finset.disjoint_left.mpr (fun z hzS hzD =>
    (mem_sdiff.mp (hDsub hzD)).2 (hSsub hzS))
  have hAlphaD (T : Finset (Fin 67)) (hT : T ⊆ D) (hTind : G.IsIndepSet T) : T.card ≤ 4 := by
    have hDisT : Disjoint S T := Finset.disjoint_left.mpr (fun z hzS hzT =>
      (Finset.disjoint_left.mp hDis hzS) (hT hzT))
    have hUnion : G.IsIndepSet ((S ∪ T : Finset (Fin 67)) : Set (Fin 67)) := by
      intro a ha b hb hab hAdj
      rcases mem_union.mp ha with haS | haT <;> rcases mem_union.mp hb with hbS | hbT
      · exact hSind haS hbS hab hAdj
      · exact hOrd b (hT hbT) a haS hAdj
      · exact hOrd a (hT haT) b hbS hAdj.symm
      · exact hTind haT hbT hab hAdj
    have hh := hUnion.card_le_indepNum
    rw [card_union_of_disjoint hDisT,hScard,hAlpha] at hh
    omega
  have hSafeD (T : Finset (Fin 67)) (hT : T ⊆ D) (hSafe : Safe G T) : T.card ≤ 5 :=
    eight_independent_highs_disjoint_safe_low_bound ctx.no14 S D T hSind hScard hDis hT hSafe
      (fun y hy l hl => hOrd l hl y hy)
  exact ⟨S,X,D,hSsub,hSind,hScard,hMarks,hXsub,hXcard,hRoot,rfl,h17,hOrd,hAlphaD,hSafeD⟩

#print axioms three_marks_regular_seventeen_low_envelope
end Erdos151.Order67.AfterIsolation
