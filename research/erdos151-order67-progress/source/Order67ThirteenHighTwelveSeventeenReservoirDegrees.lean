import Order67ThirteenHighTwelveSafeReservoirSeventeen
import Order67NineAnchorUntouchedDensity
import Order67ResidualRootDensity

/-! Every vertex of an extremal seventeen-low reservoir has four or five ordinary neighbours inside it. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

theorem safe_five_independent_three_reservoir_card_le_twelve {n : Nat} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hi : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 3)
    (hs : ∀ T ⊆ D, Safe G T → T.card ≤ 5) : D.card ≤ 12 := by
  classical
  by_contra! hn
  obtain ⟨R,hR,h13⟩ := exists_subset_card_eq (show 13 ≤ D.card by omega)
  have hFloor := induced_four_four_edge_floor hG h13 (fun T hT hI => hi T (hT.trans hR) hI)
    (floor := 33) (fun _ _ => residual_thirteen_edges_ge_33)
  have hRoof := (safe_five_reservoir_induced_edge_bounds hG (fun T hT hI => (hi T hT hI).trans (by decide : 3 ≤ 4))
    hs hR h13 (d := 0) (fun _ _ _ _ => Nat.zero_le _)).2
  omega

theorem safe_five_seventeen_all_degrees_four_or_five {n : Nat} {G : SimpleGraph (Fin n)} {D : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hi : ∀ T ⊆ D, G.IsIndepSet T → T.card ≤ 4)
    (hs : ∀ T ⊆ D, Safe G T → T.card ≤ 5) (h17 : D.card = 17) {v : Fin n} (hv : v ∈ D) :
    (D.filter (G.Adj v)).card = 4 ∨ (D.filter (G.Adj v)).card = 5 := by
  classical
  let N := D.filter (G.Adj v)
  let A := (D.erase v) \ N
  have hNS : N ⊆ D.erase v := fun z hz => mem_erase.mpr ⟨(mem_filter.mp hz).2.ne.symm,(mem_filter.mp hz).1⟩
  have hAS : A ⊆ D := sdiff_subset.trans (erase_subset _ _)
  have hSmall (T : Finset (Fin n)) (hT : T ⊆ A) (hI : G.IsIndepSet T) : T.card ≤ 3 := by
    have hSep (z : Fin n) (hz : z ∈ T) : ¬ G.Adj v z := fun hadj =>
      (mem_sdiff.mp (hT hz)).2 (mem_filter.mpr ⟨hAS (hT hz),hadj⟩)
    have hvT : v ∉ T := fun hvT => (mem_erase.mp (mem_sdiff.mp (hT hvT)).1).1 rfl
    have hAdd : G.IsIndepSet (insert v T : Finset (Fin n)) := by
      intro a ha b hb hab hadj
      rcases mem_insert.mp ha with ha | ha <;> rcases mem_insert.mp hb with hb | hb
      · exact hab (ha.trans hb.symm)
      · exact hSep b hb (ha ▸ hadj)
      · exact hSep a ha (hb ▸ hadj.symm)
      · exact hI ha hb hab hadj
    have hBound := hi (insert v T) (insert_subset hv (hT.trans hAS)) hAdd
    rw [card_insert_of_notMem hvT] at hBound
    omega
  have hA := safe_five_independent_three_reservoir_card_le_twelve hG hSmall (fun T hT => hs T (hT.trans hAS))
  have hCard := card_sdiff_add_card_eq_card hNS
  change A.card + N.card = (D.erase v).card at hCard
  rw [card_erase_of_mem hv,h17] at hCard
  have hMax := safe_five_reservoir_neighborhood hG hs v
  change N.card ≤ 5 at hMax
  change N.card = 4 ∨ N.card = 5
  omega

#print axioms safe_five_independent_three_reservoir_card_le_twelve
#print axioms safe_five_seventeen_all_degrees_four_or_five
end Erdos151.Order67
