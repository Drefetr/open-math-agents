import Order67TwelveAnchorFloor

/-! An internally witnessed residue edge can force its endpoints to share an original anchor. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def NineAnchorForcedEdge (G : SimpleGraph (Fin 67)) (R : Finset (Fin 67)) (x y : Fin 67) : Prop :=
  G.Adj x y ∧ (∃ w ∈ R, G.Adj w x ∧ G.Adj w y) ∧
    ∃ J ⊆ R, J.card = 3 ∧ G.IsIndepSet J ∧ ∀ j ∈ J, ¬ G.Adj x j ∧ ¬ G.Adj y j

open Classical in
theorem nine_anchor_forced_edge_common {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {x y : Fin 67}
    (hNo14 : ∀ K, Safe G K → K.card ≤ 13) (hI : G.IsIndepSet I) (hSize : I.card = 9)
    (hx : x ∈ residue (G := G) I) (hy : y ∈ residue (G := G) I)
    (hForced : NineAnchorForcedEdge G (residue (G := G) I) x y) :
    ∃ a ∈ I, G.Adj a x ∧ G.Adj a y := by
  obtain ⟨hxy, ⟨w, _, hwx, hwy⟩, J, hJR, hJSize, hJ, hMiss⟩ := hForced
  by_contra! hNoCommon
  let S := insert x (insert y J)
  have hSR : S ⊆ residue (G := G) I := insert_subset hx (insert_subset hy hJR)
  have hxJ : x ∉ J := fun h => (hMiss x h).2 hxy.symm
  have hyJ : y ∉ J := fun h => (hMiss y h).1 hxy
  have hxNew : x ∉ insert y J := by simp [hxy.ne, hxJ]
  have hySafe : Safe G (insert y J) := safe_insert (safe_of_independent hJ)
    (fun j hj h => (hMiss j hj).2 h.1) (fun u hu v hv h => hJ hu hv h.2.2.ne h.2.2)
  have hsSafe : Safe G S := by
    apply safe_insert hySafe
    · intro z hz hBare
      rcases mem_insert.mp hz with hzEq | hzJ
      · subst z
        exact hBare.2 ⟨w, hwx, hwy⟩
      · exact (hMiss z hzJ).1 hBare.1
    · rintro u hu v hv ⟨hxu, hxv, huv⟩
      rcases mem_insert.mp hu with huEq | huJ
      · subst u
        rcases mem_insert.mp hv with hvEq | hvJ
        · subst v
          exact G.irrefl huv
        · exact (hMiss v hvJ).1 hxv
      · exact (hMiss u huJ).1 hxu
  have hCombined : Safe G (I ∪ S) := by
    refine safe_union_of_no_cross_triangle (safe_of_independent hI) hsSafe ?_ ?_ ?_
    · intro a ha z hz hb
      exact residue_misses_anchors (hSR hz) a ha
        ⟨hb.1.symm, fun ⟨v, hva, hvz⟩ => hb.2 ⟨v, hvz, hva⟩⟩
    · rintro a ha b hb z hz ⟨hab, _, _⟩
      exact hI ha hb hab.ne hab
    · rintro u hu v hv a ha ⟨huv, hua, hva⟩
      simp only [S, mem_insert] at hu hv
      rcases hu with rfl | rfl | hu
      · rcases hv with rfl | rfl | hv
        · exact G.irrefl huv
        · exact hNoCommon a ha hua.symm hva.symm
        · exact (hMiss v hv).1 huv
      · rcases hv with rfl | rfl | hv
        · exact hNoCommon a ha hva.symm hua.symm
        · exact G.irrefl huv
        · exact (hMiss v hv).2 huv
      · rcases hv with rfl | rfl | hv
        · exact (hMiss u hu).1 huv.symm
        · exact (hMiss u hu).2 huv.symm
        · exact hJ hu hv huv.ne huv
  have hDis : Disjoint I S := Finset.disjoint_left.mpr fun u huI huS => (mem_residue.mp (hSR huS)).1 huI
  have hCard := hNo14 _ hCombined
  rw [card_union_of_disjoint hDis, hSize] at hCard
  change 9 + (insert x (insert y J)).card ≤ 13 at hCard
  rw [card_insert_of_notMem hxNew, card_insert_of_notMem hyJ, hJSize] at hCard
  omega

open Classical in
theorem nine_anchor_unique_forced_neighbors_independent {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} {a x y z : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ residue (G := G) I) (hz : z ∈ residue (G := G) I)
    (hxy : NineAnchorForcedEdge G (residue (G := G) I) x y)
    (hxz : NineAnchorForcedEdge G (residue (G := G) I) x z) : ¬ G.Adj y z := by
  have hxR := (mem_filter.mp hx).1
  have hxUnique := (mem_filter.mp hx).2
  have hAnchor {v : Fin 67} (hv : v ∈ residue (G := G) I)
      (hF : NineAnchorForcedEdge G (residue (G := G) I) x v) : G.Adj a x ∧ G.Adj a v := by
    obtain ⟨b, hb, hbx, hbv⟩ := nine_anchor_forced_edge_common hNo14 hI hSize hxR hv hF
    have h : b ∈ ordinaryNeighbors (G := G) I x := mem_ordinaryNeighbors.mpr ⟨hb, hbx.symm⟩
    have heq : b = a := by simpa only [hxUnique, mem_singleton] using h
    exact heq ▸ ⟨hbx, hbv⟩
  obtain ⟨hax, hay⟩ := hAnchor hy hxy
  have haz := (hAnchor hz hxz).2
  intro hyz
  have hTri : G.IsNClique 3 ({x, y, z} : Finset (Fin 67)) :=
    is3Clique_iff.mpr ⟨x, y, z, hxy.1, hxz.1, hyz, rfl⟩
  exact hG _ (hTri.insert (a := a) (by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl | rfl <;> assumption))

open Classical in
/-- A residue vertex is a candidate for ordinary uniqueness if its forced neighbors are independent. -/
noncomputable def nineAnchorUniqueCandidates (G : SimpleGraph (Fin 67)) (R : Finset (Fin 67)) :
    Finset (Fin 67) :=
  R.filter fun x => ∀ y ∈ R, ∀ z ∈ R,
    NineAnchorForcedEdge G R x y → NineAnchorForcedEdge G R x z → ¬ G.Adj y z

open Classical in
theorem nine_anchor_ordinary_unique_sum_le_candidates {G : SimpleGraph (Fin 67)}
    {I : Finset (Fin 67)} (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 9) :
    let R := residue (G := G) I
    (∑ a ∈ I, (ordinaryUnique (G := G) I R a).card) ≤ (nineAnchorUniqueCandidates G R).card := by
  dsimp only
  rw [ordinaryUnique_card_sum]
  apply card_le_card
  intro x hx
  obtain ⟨hxR, hxOne⟩ := mem_filter.mp hx
  obtain ⟨a, ha⟩ := card_eq_one.mp hxOne
  have hxUnique : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a :=
    mem_filter.mpr ⟨hxR, ha⟩
  exact mem_filter.mpr ⟨hxR, fun _ hy _ hz hxy hxz =>
    nine_anchor_unique_forced_neighbors_independent hG hNo14 hI hSize hxUnique hy hz hxy hxz⟩

end Erdos151.Order67
