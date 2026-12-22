import Order67TenAnchorSizeTwoPairs
import Order67TenAnchorTwelveBare

/-! The unique vertices and their bare neighbors in the size-one tight residue. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

open Classical in
theorem ten_anchor_size_one_tight_untouched_size {I : Finset (Fin 67)} {a x : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (hOne : (privateGroup (G := G) I a).card = 1)
    (hCost : crossContacts (G := G) I (residue (G := G) I) a ≤ 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    let R := residue (G := G) I
    let T := tenAnchorUntouched G I (privateGroup (G := G) I a)
    (T.filter (Bare G x)).card = 2 ∧ T.card = 11 ∧ crossContacts (G := G) I R a = 1 := by
  classical
  let R := residue (G := G) I
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let B := T.filter (Bare G x)
  let W := T \ insert x B
  have hSpend := ten_anchor_untouched_add_cross (G := G) (I := I) a
  change R.card ≤ T.card + crossContacts (G := G) I R a at hSpend
  change R.card = 12 at hR
  change crossContacts (G := G) I R a ≤ 1 at hCost
  obtain ⟨hCard, _, hW⟩ := ten_anchor_untouched_unique_split hNo14 hI hSize ha hx
  change T.card = W.card + B.card + 1 at hCard
  have hTsub : T ⊆ R := fun _ ht => (mem_tenAnchorUntouched.mp ht).1
  have hBsub : B ⊆ R.filter (Bare G x) := filter_subset_filter _ hTsub
  have hB := (card_le_card hBsub).trans
    (ten_anchor_twelve_ambient_bare_degree_le_two hG hNo14 hI hSize hR hEdges (mem_filter.mp hx).1)
  have hPC : P.card = 1 := hOne
  have hWC : W.card ≤ 8 := card_le_eight_of_independent_two hG (fun S hs hInd => by
    have hc := hW S hs hInd
    change P.card + S.card ≤ 3 at hc
    omega)
  change B.card = 2 ∧ T.card = 11 ∧ crossContacts (G := G) I R a = 1
  omega

open Classical in
private theorem common_neighbors_le_one_of_two_bare {I T : Finset (Fin 67)} {x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (hTR : T ⊆ residue (G := G) I)
    (hxy : G.Adj x y) (hTwo : (T.filter (Bare G x)).card = 2) :
    (T.filter fun z => G.Adj x z ∧ G.Adj y z).card ≤ 1 := by
  classical
  let A := T.filter (Bare G x)
  let C := T.filter fun z => G.Adj x z ∧ G.Adj y z
  have hA : G.IsIndepSet A := bareNeighbors_independent G T x
  have hC : G.IsIndepSet C := common_set_independent hG hxy
  change C.card ≤ 1
  by_contra! hBig
  obtain ⟨V, hV, hVCard⟩ := exists_subset_card_eq (show 2 ≤ C.card by omega)
  have hMiss (u v : Fin 67) (hu : u ∈ A) (hv : v ∈ C) : ¬ G.Adj u v := fun h =>
    (mem_filter.mp hu).2.2 ⟨v, (mem_filter.mp hv).2.1.symm, h.symm⟩
  have hInd : G.IsIndepSet (A ∪ V : Finset (Fin 67)) := by
    intro u hu v hv hne huv
    rcases mem_union.mp hu with hu | hu <;> rcases mem_union.mp hv with hv | hv
    · exact hA hu hv hne huv
    · exact hMiss u v hu (hV hv) huv
    · exact hMiss v u hv (hV hu) huv.symm
    · exact hC (hV hu) (hV hv) hne huv
  have hDis : Disjoint A V := Finset.disjoint_left.mpr (fun u hu hv =>
    (mem_filter.mp hu).2.2 ⟨y, hxy.symm, (mem_filter.mp (hV hv)).2.2⟩)
  have hSub : A ∪ V ⊆ residue (G := G) I := (union_subset
    (filter_subset _ _) (hV.trans (filter_subset _ _))).trans hTR
  have hc := ten_anchor_residue_independent_bound hNo14 hI hSize hSub hInd
  change A.card = 2 at hTwo
  rw [card_union_of_disjoint hDis, hTwo, hVCard] at hc
  omega

open Classical in
/-- Two uniques at the size-one group cannot fit when at most one edge
reaches that group from the twelve-vertex residue. -/
theorem ten_anchor_size_one_two_uniques_tight_cost_absurd {I : Finset (Fin 67)} {a x y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 12)
    (hEdges : (G.induce (residue (G := G) I : Set (Fin 67))).edgeFinset.card = 26)
    (hOne : (privateGroup (G := G) I a).card = 1)
    (hCost : crossContacts (G := G) I (residue (G := G) I) a ≤ 1)
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hy : y ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) (hne : x ≠ y) : False := by
  classical
  let P := privateGroup (G := G) I a
  let T := tenAnchorUntouched G I P
  let X : Finset (Fin 67) := {x, y}
  let A := T.filter (Bare G x)
  let B := T.filter (Bare G y)
  let C := T.filter fun z => G.Adj x z ∧ G.Adj y z
  let E := X ∪ (A ∪ B ∪ C)
  let W := T \ E
  obtain ⟨hA, hT, _⟩ := ten_anchor_size_one_tight_untouched_size hG hNo14 hI hSize ha hR hEdges hOne hCost hx
  obtain ⟨hB, _, _⟩ := ten_anchor_size_one_tight_untouched_size hG hNo14 hI hSize ha hR hEdges hOne hCost hy
  change A.card = 2 at hA
  change B.card = 2 at hB
  change T.card = 11 at hT
  have hxy : G.Adj x y := two_uniques_adjacent hLocal ha hx hy hne
  have hC : C.card ≤ 1 := common_neighbors_le_one_of_two_bare hG hNo14 hI hSize
    (fun _ hz => (mem_tenAnchorUntouched.mp hz).1) hxy hA
  have hX : X.card = 2 := by simp [X, hne]
  have hE : E.card ≤ 7 := by
    have hAB := card_union_le A B
    have hABC := card_union_le (A ∪ B) C
    have he := card_union_le X (A ∪ B ∪ C)
    change E.card ≤ 7
    change E.card ≤ X.card + (A ∪ B ∪ C).card at he
    omega
  have hWide : 4 ≤ W.card := by
    have hPartition := card_inter_add_card_sdiff T E
    have hInter : (T ∩ E).card ≤ E.card := card_le_card inter_subset_right
    change (T ∩ E).card + W.card = T.card at hPartition
    omega
  obtain ⟨u, hu, v, hv, huv, hMissing⟩ : ∃ u ∈ W, ∃ v ∈ W, u ≠ v ∧ ¬ G.Adj u v := by
    by_contra hNoPair
    obtain ⟨S, hS, hFour⟩ := exists_subset_card_eq hWide
    apply hG S ⟨?_, hFour⟩
    intro u hu v hv huv
    by_contra hMissing
    exact hNoPair ⟨u, hS hu, v, hS hv, huv, hMissing⟩
  let Y : Finset (Fin 67) := {u, v}
  have hY : Y.card = 2 := by simp [Y, huv]
  have hYW : Y ⊆ W := insert_subset hu (singleton_subset_iff.mpr hv)
  have hXT : X ⊆ T := insert_subset (ten_anchor_unique_is_untouched hx)
    (singleton_subset_iff.mpr (ten_anchor_unique_is_untouched hy))
  have hYT : Y ⊆ T := hYW.trans sdiff_subset
  have hDis : Disjoint X Y := Finset.disjoint_left.mpr fun z hzX hzY =>
    (mem_sdiff.mp (hYW hzY)).2 (mem_union_left _ hzX)
  have hOutside (w : Fin 67) (hw : w ∈ Y) : w ∉ A ∧ w ∉ B ∧ w ∉ C := by
    have h := (mem_sdiff.mp (hYW hw)).2
    change w ∉ X ∪ (A ∪ B ∪ C) at h
    simp only [mem_union, not_or] at h
    exact ⟨h.2.1.1, h.2.1.2, h.2.2⟩
  have hCommon (w : Fin 67) (hw : w ∈ Y) : ¬ (G.Adj x w ∧ G.Adj y w) := fun h =>
    (hOutside w hw).2.2 (mem_filter.mpr ⟨hYT hw, h⟩)
  have hIndY : G.IsIndepSet Y := by
    intro a ha b hb hne hab
    simp only [mem_coe, Y, mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact hne rfl
    · exact hMissing hab
    · exact hMissing hab.symm
    · exact hne rfl
  have hSingleton (w : Fin 67) : G.IsIndepSet ({w} : Finset (Fin 67)) := by
    intro a ha b hb hne
    simp only [mem_coe, mem_singleton] at ha hb
    exact (hne (ha.trans hb.symm)).elim
  have hNonbare : ¬ Bare G x y := fun h => h.2 ⟨a, (unique_anchor_contact hx).symm, (unique_anchor_contact hy).symm⟩
  have hXSafe : Safe G X := by
    change Safe G (({x} : Finset (Fin 67)) ∪ {y})
    exact safe_union_of_independent (hSingleton x) (hSingleton y) (by
      intro u hu v hv
      simp only [mem_singleton] at hu hv
      subst u
      subst v
      exact hNonbare)
  have hSafe : Safe G (X ∪ Y) := by
    refine safe_union_of_no_cross_triangle hXSafe (safe_of_independent hIndY) ?_ ?_ ?_
    · intro z hz w hw hb
      simp only [X, mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact (hOutside w hw).1 (mem_filter.mpr ⟨hYT hw, hb⟩)
      · exact (hOutside w hw).2.1 (mem_filter.mpr ⟨hYT hw, hb⟩)
    · rintro z hz w hw t ht ⟨hzw, hzt, hwt⟩
      simp only [X, mem_insert, mem_singleton] at hz hw
      rcases hz with rfl | rfl <;> rcases hw with rfl | rfl
      · exact G.irrefl hzw
      · exact hCommon t ht ⟨hzt, hwt⟩
      · exact hCommon t ht ⟨hwt, hzt⟩
      · exact G.irrefl hzw
    · rintro z hz w hw t ht ⟨hzw, _, _⟩
      exact hIndY hz hw hzw.ne hzw
  have hMiss (z : Fin 67) (hz : z ∈ X) (j : Fin 67) (hj : j ∈ I.erase a) : ¬ G.Adj z j := by
    simp only [X, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    · exact ordinary_unique_misses_retained hx j hj
    · exact ordinary_unique_misses_retained hy j hj
  have hCap := ten_anchor_untouched_safe_budget hNo14 hI hSize ha (P := P) Subset.rfl
    (union_subset hXT hYT) hSafe (by
      rintro z hz w hw j hj ⟨hzw, hzj, hwj⟩
      rcases mem_union.mp hz with hz | hz <;> rcases mem_union.mp hw with hw | hw
      · exact hMiss z hz j hj hzj
      · exact hMiss z hz j hj hzj
      · exact hMiss w hw j hj hwj
      · exact hIndY hz hw hzw.ne hzw)
  have hPC : P.card = 1 := hOne
  rw [card_union_of_disjoint hDis, hPC, hX, hY] at hCap
  omega

end Erdos151.Order67
