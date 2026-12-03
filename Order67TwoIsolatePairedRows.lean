import Order67BarePacking
import Lean.Elab.Tactic.Omega

/-! A spare-vertex contradiction for two paired-leaf rows. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- Two rows consist of disjoint two-element `D` sets and one additional
vertex each. Each spare in `W` meets each row twice. When the extra vertices
agree, at most two neighbors in `W` leave a spare missing that common vertex;
when they differ, the stated `hDistinctMiss` records the degree-exhaustion
argument. Either spare must meet all four `D` vertices, contradicting any
cross-edge between the two `D` sets in a triangle-free graph.

The graph-to-count bridge supplies the two `D` sets, cross-edge, row contact
counts, and the degree-exhaustion condition for distinct extra vertices. -/
theorem paired_rows_spare_contradiction {n : Nat} {G : SimpleGraph (Fin n)}
    (hTriangleFree : G.CliqueFree 3) (W D E : Finset (Fin n)) (r t : Fin n)
    (hW : W.card = 8) (hD : D.card = 2) (hE : E.card = 2)
    (hDW : D ⊆ W) (hEW : E ⊆ W) (hrW : r ∈ W) (htW : t ∈ W)
    (hCommonDegree : r = t → (W.filter (G.Adj r)).card ≤ 2)
    (hDistinctMiss : r ≠ t → ∀ v ∈ W \ (insert r (insert t (D ∪ E))),
      ¬ G.Adj r v ∧ ¬ G.Adj t v)
    (hContacts : ∀ v ∈ W \ (insert r (insert t (D ∪ E))),
      ((D ∪ {r}).filter (G.Adj v)).card = 2 ∧
      ((E ∪ {t}).filter (G.Adj v)).card = 2)
    (hCross : ∃ d ∈ D, ∃ e ∈ E, G.Adj d e) : False := by
  let Z := insert r (insert t (D ∪ E))
  let B := W \ Z
  have hZsub : Z ⊆ W := by
    dsimp [Z]
    simp only [insert_subset_iff, union_subset_iff]
    exact ⟨hrW, htW, hDW, hEW⟩
  have hDE : (D ∪ E).card ≤ 4 := by
    have h := card_union_le D E
    omega
  have hZsix : Z.card ≤ 6 := by
    have h1 := card_insert_le r (insert t (D ∪ E))
    have h2 := card_insert_le t (D ∪ E)
    dsimp [Z]
    omega
  have hBsum := card_sdiff_add_card_eq_card hZsub
  change B.card + Z.card = W.card at hBsum
  have hBtwo : 2 ≤ B.card := by omega
  have hSpare : ∃ v ∈ B, ¬ G.Adj r v ∧ ¬ G.Adj t v := by
    by_cases hrt : r = t
    · have hZfive : Z.card ≤ 5 := by
        subst t
        dsimp [Z]
        have hh := card_insert_le r (D ∪ E)
        simpa using hh.trans (by omega : (D ∪ E).card + 1 ≤ 5)
      have hBthree : 3 ≤ B.card := by omega
      by_contra! hnone
      have hSub : B ⊆ W.filter (G.Adj r) := by
        intro v hv
        apply mem_filter.mpr
        refine ⟨(mem_sdiff.mp hv).1, ?_⟩
        by_cases hh : G.Adj r v
        · exact hh
        · simpa [← hrt] using hnone v hv hh
      have hh := card_le_card hSub
      have hd := hCommonDegree hrt
      omega
    · obtain ⟨v, hv⟩ := card_pos.mp (show 0 < B.card by omega)
      exact ⟨v, hv, hDistinctMiss hrt v hv⟩
  obtain ⟨v, hv, hrv, htv⟩ := hSpare
  have hvr : ¬ G.Adj v r := fun h => hrv h.symm
  have hvt : ¬ G.Adj v t := fun h => htv h.symm
  have hc := hContacts v hv
  have hFD : (D.filter (G.Adj v)).card = 2 := by
    simpa [filter_union, filter_insert, hvr] using hc.1
  have hFE : (E.filter (G.Adj v)).card = 2 := by
    simpa [filter_union, filter_insert, hvt] using hc.2
  have hDA : D ⊆ D.filter (G.Adj v) := by
    have heq : D.filter (G.Adj v) = D :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    rw [heq]
  have hEA : E ⊆ E.filter (G.Adj v) := by
    have heq : E.filter (G.Adj v) = E :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    rw [heq]
  obtain ⟨d, hd, e, he, hde⟩ := hCross
  have hvd : G.Adj v d := (mem_filter.mp (hDA hd)).2
  have hve : G.Adj v e := (mem_filter.mp (hEA he)).2
  have hind := G.isIndepSet_neighborSet_of_triangleFree hTriangleFree v
  exact hind hvd hve hde.ne hde

open Classical in
/-- Two known neighbors exhaust a vertex of degree at most two. -/
theorem degree_two_saturated_misses {n : Nat} {G : SimpleGraph (Fin n)}
    {r v : Fin n} (M : Finset (Fin n))
    (hDegree : G.degree r ≤ 2) (hContacts : 2 ≤ (M.filter (G.Adj r)).card)
    (hv : v ∉ M) : ¬ G.Adj r v := by
  intro hAdj
  let A := M.filter (G.Adj r)
  have hvA : v ∉ A := fun h => hv (mem_filter.mp h).1
  have hSub : insert v A ⊆ G.neighborFinset r := by
    intro x hx
    simp only [mem_insert] at hx
    rcases hx with rfl | hx
    · exact (mem_neighborFinset G r _).mpr hAdj
    · exact (mem_neighborFinset G r x).mpr (mem_filter.mp hx).2
  have hBound := card_le_card hSub
  rw [card_insert_of_notMem hvA, G.card_neighborFinset_eq_degree] at hBound
  change 2 ≤ A.card at hContacts
  omega

open Classical in
/-- A spare lies outside either opposite triple and outside the selected
leaf sets, provided those leaf sets are disjoint from the nonmark set `W`.
Thus two contacts to each opposite row exhaust the corresponding degree-two
extra vertex and force both extra vertices to miss the spare. -/
theorem paired_rows_spare_misses_of_saturation {n : Nat} {G : SimpleGraph (Fin n)}
    (W D E Lr Lt : Finset (Fin n)) (r t v : Fin n)
    (hv : v ∈ W \ (insert r (insert t (D ∪ E))))
    (hLr : Disjoint Lr W) (hLt : Disjoint Lt W)
    (hrDegree : G.degree r ≤ 2) (htDegree : G.degree t ≤ 2)
    (hrContacts : 2 ≤ ((E ∪ {t} ∪ Lr).filter (G.Adj r)).card)
    (htContacts : 2 ≤ ((D ∪ {r} ∪ Lt).filter (G.Adj t)).card) :
    ¬ G.Adj r v ∧ ¬ G.Adj t v := by
  have hvW := (mem_sdiff.mp hv).1
  have hvZ := (mem_sdiff.mp hv).2
  have hvE : v ∉ E := by
    intro h
    apply hvZ
    simp [h]
  have hvD : v ∉ D := by
    intro h
    apply hvZ
    simp [h]
  have hvr : v ≠ r := by
    intro h
    apply hvZ
    simp [h]
  have hvt : v ≠ t := by
    intro h
    apply hvZ
    simp [h]
  have hvLr : v ∉ Lr := fun h => (Finset.disjoint_left.mp hLr) h hvW
  have hvLt : v ∉ Lt := fun h => (Finset.disjoint_left.mp hLt) h hvW
  constructor
  · apply degree_two_saturated_misses (E ∪ {t} ∪ Lr) hrDegree hrContacts
    simp [hvE, hvt, hvLr]
  · apply degree_two_saturated_misses (D ∪ {r} ∪ Lt) htDegree htContacts
    simp [hvD, hvr, hvLt]

open Classical in
/-- Two contacts from a vertex of `D` into the opposite triple yield a
cross-edge into its two-element part `E`: the extra vertex `t` can account
for at most one contact. -/
theorem paired_rows_cross_edge_of_two_contacts {n : Nat} {G : SimpleGraph (Fin n)}
    (D E : Finset (Fin n)) (t : Fin n)
    (hTwo : ∃ d ∈ D, 2 ≤ ((E ∪ {t}).filter (G.Adj d)).card) :
    ∃ d ∈ D, ∃ e ∈ E, G.Adj d e := by
  obtain ⟨d, hd, hContacts⟩ := hTwo
  by_contra! hNone
  have hEmpty : E.filter (G.Adj d) = ∅ := by
    apply filter_eq_empty_iff.mpr
    intro e he hde
    exact hNone d hd e he hde
  have hBound : ((E ∪ {t}).filter (G.Adj d)).card ≤ 1 := by
    rw [filter_union, hEmpty]
    simpa using (card_filter_le (s := ({t} : Finset (Fin n))) (G.Adj d))
  omega

open Classical in
/-- Paired-row contradiction with the distinct-extra-vertex misses and the
cross-edge derived from row saturation. `Lr` and `Lt` are the selected
leaf vertices in the opposite rows; they lie outside the nonmark set `W`.
The graph-to-count bridge supplies the two-contact, degree, and row-contact
assumptions, as well as the common-extra-vertex degree bound inside `W`. -/
theorem paired_rows_saturated_contradiction {n : Nat} {G : SimpleGraph (Fin n)}
    (hTriangleFree : G.CliqueFree 3) (W D E Lr Lt : Finset (Fin n)) (r t : Fin n)
    (hW : W.card = 8) (hD : D.card = 2) (hE : E.card = 2)
    (hDW : D ⊆ W) (hEW : E ⊆ W) (hrW : r ∈ W) (htW : t ∈ W)
    (hCommonDegree : r = t → (W.filter (G.Adj r)).card ≤ 2)
    (hLr : Disjoint Lr W) (hLt : Disjoint Lt W)
    (hDistinctRows : r ≠ t → G.degree r ≤ 2 ∧ G.degree t ≤ 2 ∧
      2 ≤ ((E ∪ {t} ∪ Lr).filter (G.Adj r)).card ∧
      2 ≤ ((D ∪ {r} ∪ Lt).filter (G.Adj t)).card)
    (hContacts : ∀ v ∈ W \ (insert r (insert t (D ∪ E))),
      ((D ∪ {r}).filter (G.Adj v)).card = 2 ∧
      ((E ∪ {t}).filter (G.Adj v)).card = 2)
    (hTwo : ∃ d ∈ D, 2 ≤ ((E ∪ {t}).filter (G.Adj d)).card) : False := by
  apply paired_rows_spare_contradiction hTriangleFree W D E r t hW hD hE
    hDW hEW hrW htW hCommonDegree ?_ hContacts
    (paired_rows_cross_edge_of_two_contacts D E t hTwo)
  intro hrt v hv
  obtain ⟨hr, ht, hrc, htc⟩ := hDistinctRows hrt
  exact paired_rows_spare_misses_of_saturation W D E Lr Lt r t v hv hLr hLt hr ht hrc htc

end Erdos151.Order67
