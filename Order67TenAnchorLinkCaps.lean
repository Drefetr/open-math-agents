import Order67TwelveAnchorFloor
import Order67ResidualDensity

/-! Safe extensions inside an ordinary link of a ten-anchor residue. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

/-- Residual vertices ordinarily adjacent to an anchor. -/
noncomputable def tenAnchorLink (I : Finset (Fin 67)) (a : Fin 67) : Finset (Fin 67) := by
  classical
  exact (residue (G := G) I).filter (G.Adj a)

private theorem tenAnchorBareReverse {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

theorem tenAnchorUniqueLink {I : Finset (Fin 67)} {a : Fin 67} (_ha : a ∈ I) :
    ordinaryUnique (G := G) I (residue (G := G) I) a ⊆ tenAnchorLink (G := G) I a := by
  classical
  intro x hx
  obtain ⟨hxR, hxEq⟩ := mem_filter.mp hx
  have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [hxEq]; simp
  exact mem_filter.mpr ⟨hxR, (mem_ordinaryNeighbors.mp haN).2.symm⟩

private theorem tenAnchorUniquePrivate {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    OrdinaryPrivateAt G I a x := by
  have heq := (mem_filter.mp hx).2
  have ha : a ∈ ordinaryNeighbors (G := G) I x := by rw [heq]; simp
  refine ⟨(mem_residue.mp (mem_filter.mp hx).1).1, (mem_ordinaryNeighbors.mp ha).2, ?_⟩
  intro j hj hne hadj
  have hm := mem_ordinaryNeighbors.mpr ⟨hj, hadj⟩
  exact hne (by simpa only [heq, mem_singleton] using hm)

/-- At a local anchor, the ordinary-unique residual fiber has at most two
vertices: three would be pairwise adjacent and form a clique with the anchor. -/
theorem ten_anchor_unique_le_two {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hLocal : OrdinaryLocal G I) (ha : a ∈ I) :
    (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨T, hT, hCard⟩ := exists_subset_card_eq
    (show 3 ≤ (ordinaryUnique (G := G) I (residue (G := G) I) a).card by omega)
  have hTriangle : G.IsNClique 3 T :=
    ⟨fun x hx y hy hne => hLocal.2 a ha x y (tenAnchorUniquePrivate (hT hx))
      (tenAnchorUniquePrivate (hT hy)) hne, hCard⟩
  exact hClique _ (hTriangle.insert (a := a) (fun x hx => (tenAnchorUniquePrivate (hT hx)).2.1.symm))

/-- An anchor link is triangle-free, since a link triangle together with its
anchor would be a four-clique. -/
theorem ten_anchor_link_triangle_free {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) :
    G.CliqueFreeOn (tenAnchorLink (G := G) I a : Set (Fin 67)) 3 := by
  classical
  intro S hS hTriangle
  apply hClique _
  apply hTriangle.insert (a := a)
  intro x hx
  exact (mem_filter.mp (hS hx)).2

/-- An independent subset of an anchor link fits together with its unique
fiber, the bare private group, and the other anchors. -/
theorem local_anchor_link_independent_budget {I J : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (ha : a ∈ I)
    (hJSub : J ⊆ tenAnchorLink (G := G) I a \ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hJ : G.IsIndepSet J) :
    J.card + (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card + I.card ≤ 14 := by
  classical
  let P := privateGroup (G := G) I a
  let R := residue (G := G) I
  let U := ordinaryUnique (G := G) I R a
  let A := tenAnchorLink (G := G) I a
  have hUsub : U ⊆ A := tenAnchorUniqueLink ha
  have hJlink : J ⊆ A := hJSub.trans sdiff_subset
  have hUR : U ⊆ R := filter_subset _ _
  have hJR : J ⊆ R := hJlink.trans (filter_subset _ _)
  have hSafe : Safe G ((I.erase a ∪ P) ∪ (U ∪ J)) := by
    apply safe_link_union_private hClique hI (privateGroup_independent I a) hJ
      (fun p hp => privateGroup_bare hp) (privateGroup_pair_compatible)
    · intro x hx
      have hxA : x ∈ A := (mem_union.mp hx).elim (hUsub ·) (hJlink ·)
      exact (mem_filter.mp hxA).2
    · intro b hb x hx hBare
      have hxR : x ∈ R := (mem_union.mp hx).elim (hUR ·) (hJR ·)
      exact residue_misses_anchors hxR b (mem_of_mem_erase hb) (tenAnchorBareReverse hBare)
    · intro x hx b hb hxb
      have hEq := (mem_filter.mp hx).2
      have hbN : b ∈ ordinaryNeighbors (G := G) I x :=
        mem_ordinaryNeighbors.mpr ⟨mem_of_mem_erase hb, hxb⟩
      have hbEq : b = a := by simpa only [hEq, mem_singleton] using hbN
      exact (mem_erase.mp hb).1 hbEq
  have hIP : Disjoint (I.erase a) P := (privateGroup_disjoint_anchors I a).mono_left (erase_subset _ _)
  have hAll : Disjoint (I.erase a ∪ P) (U ∪ J) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxR : x ∈ R := (mem_union.mp hy).elim (hUR ·) (hJR ·)
    rcases mem_union.mp hx with hxI | hxP
    · exact (mem_residue.mp hxR).1 (mem_of_mem_erase hxI)
    · exact Finset.disjoint_left.mp (residue_disjoint_privateGroup I a) hxR hxP
  have hUJ : Disjoint U J := by
    apply Finset.disjoint_left.mpr
    intro x hxU hxJ
    exact (mem_sdiff.mp (hJSub hxJ)).2 hxU
  have hBound := hNo14 _ hSafe
  rw [card_union_of_disjoint hAll, card_union_of_disjoint hIP,
    card_union_of_disjoint hUJ, card_erase_of_mem ha] at hBound
  have hPositive : 0 < I.card := card_pos.mpr ⟨a, ha⟩
  change J.card + P.card + U.card + I.card ≤ 14
  omega

/-- The safe extension budget leaves four slots on a ten-anchor link. -/
theorem ten_anchor_link_independent_budget {I J : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hJSub : J ⊆ tenAnchorLink (G := G) I a \ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hJ : G.IsIndepSet J) :
    J.card + (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 4 := by
  have h := local_anchor_link_independent_budget hClique hNo14 hI ha hJSub hJ
  omega

theorem triangleFree_independentThree_card_le_eight {W : Finset (Fin 67)}
    (hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 3) : W.card ≤ 8 := by
  classical
  by_contra! hLarge
  obtain ⟨S, hSW, hSize⟩ := exists_subset_card_eq (show 9 ≤ W.card by omega)
  let e : S ≃ Fin 9 := Fintype.equivFinOfCardEq (by simpa using hSize)
  let f : Fin 9 ↪ Fin 67 := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hTriangle9 : (G.comap f).CliqueFree 3 := by
    intro T hT
    have hTG := hT.map.mono (map_comap_le f G)
    apply hTriangle ?_ hTG
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hSW (e.symm i).property
  have hNoFour : (G.comap f)ᶜ.CliqueFree 4 := by
    intro T hT
    have hIndT : (G.comap f).IsIndepSet T := by
      simpa only [isClique_compl] using hT.1
    have hIndMap : G.IsIndepSet (T.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hIndT hi hj (fun he => hne (congrArg f he)) hxy
    have hMapSub : T.map f ⊆ W := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hSW (e.symm i).property
    have hb := hSmall (T.map f) hMapSub hIndMap
    rw [card_map, hT.2] at hb
    omega
  exact ramseyThreeFourOnNine (G.comap f) hTriangle9 hNoFour

/-- Once the private and ordinary-unique fibers occupy at least one slot,
the remaining link has at most eight vertices by R(3,4) ≤ 9. -/
theorem ten_anchor_link_le_unique_add_eight {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hOccupied : 1 ≤ (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card) :
    (tenAnchorLink (G := G) I a).card ≤
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card + 8 := by
  classical
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  have hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3 := by
    intro S hS hC
    exact ten_anchor_link_triangle_free hClique (hS.trans (coe_subset.mpr sdiff_subset)) hC
  have hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 3 := by
    intro J hJW hInd
    have hb := ten_anchor_link_independent_budget hClique hNo14 hI hSize ha hJW hInd
    omega
  have hEight := triangleFree_independentThree_card_le_eight hTriangle hSmall
  have hSub : U ⊆ A := tenAnchorUniqueLink ha
  have hPart := card_sdiff_add_card_inter A U
  rw [inter_eq_right.mpr hSub] at hPart
  change W.card + U.card = A.card at hPart
  change A.card ≤ U.card + 8
  omega

theorem triangleFree_independentTwo_card_le_five {W : Finset (Fin 67)}
    (hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 2) : W.card ≤ 5 := by
  classical
  by_contra! hLarge
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < W.card by omega)
  let N := W.filter (G.Adj v)
  let M := W.erase v \ N
  have hNSub : N ⊆ W.erase v := by
    intro x hx
    obtain ⟨hxW, hvx⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨hvx.ne.symm, hxW⟩
  have hNInd : G.IsIndepSet N := by
    intro x hx y hy hne hxy
    have hvx := (mem_filter.mp hx).2
    have hvy := (mem_filter.mp hy).2
    have ht : G.IsNClique 3 ({v, x, y} : Finset (Fin 67)) :=
      is3Clique_iff.mpr ⟨v, x, y, hvx, hvy, hxy, rfl⟩
    apply hTriangle ?_ ht
    intro z hz
    simp only [mem_coe, mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact hv
    · exact (mem_filter.mp hx).1
    · exact (mem_filter.mp hy).1
  have hN : N.card ≤ 2 := hSmall N (filter_subset _ _) hNInd
  have hMClique : G.IsClique (M : Set (Fin 67)) := by
    intro x hx y hy hxyNe
    by_contra hxy
    have hxW := mem_of_mem_erase (mem_sdiff.mp hx).1
    have hyW := mem_of_mem_erase (mem_sdiff.mp hy).1
    have hvx : ¬ G.Adj v x := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxW, h⟩)
    have hvy : ¬ G.Adj v y := fun h => (mem_sdiff.mp hy).2 (mem_filter.mpr ⟨hyW, h⟩)
    have hvxNe : v ≠ x := (mem_erase.mp (mem_sdiff.mp hx).1).1.symm
    have hvyNe : v ≠ y := (mem_erase.mp (mem_sdiff.mp hy).1).1.symm
    have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
      intro a ha b hb _ hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl hab
      · exact hxy hab
      · exact hxy hab.symm
      · exact G.irrefl hab
    have hTriple : G.IsIndepSet ({v, x, y} : Finset (Fin 67)) := by
      apply indep_insert_of_misses hPair
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hvx
      · exact hvy
    have hSub : ({v, x, y} : Finset (Fin 67)) ⊆ W := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact hv
      · exact hxW
      · exact hyW
    have hb := hSmall _ hSub hTriple
    have hCard : ({v, x, y} : Finset (Fin 67)).card = 3 := by simp [hvxNe, hvyNe, hxyNe]
    omega
  have hM : M.card ≤ 2 := by
    by_contra! hBig
    obtain ⟨T, hTM, hTCard⟩ := exists_subset_card_eq (show 3 ≤ M.card by omega)
    have hCliqueT : G.IsNClique 3 T := ⟨hMClique.subset (coe_subset.mpr hTM), hTCard⟩
    apply hTriangle ?_ hCliqueT
    exact (coe_subset.mpr hTM).trans (coe_subset.mpr ((sdiff_subset : M ⊆ W.erase v).trans (erase_subset _ _)))
  have hPart := card_sdiff_add_card_inter (W.erase v) N
  rw [inter_eq_right.mpr hNSub, card_erase_of_mem hv] at hPart
  change M.card + N.card = W.card - 1 at hPart
  omega

/-- With two occupied slots, R(3,3) ≤ 6 leaves at most five vertices
outside the ordinary-unique fiber. -/
theorem ten_anchor_link_le_unique_add_five {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hOccupied : 2 ≤ (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card) :
    (tenAnchorLink (G := G) I a).card ≤
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card + 5 := by
  classical
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  have hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3 := by
    intro S hS hC
    exact ten_anchor_link_triangle_free hClique (hS.trans (coe_subset.mpr sdiff_subset)) hC
  have hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 2 := by
    intro J hJW hInd
    have hb := ten_anchor_link_independent_budget hClique hNo14 hI hSize ha hJW hInd
    omega
  have hFive := triangleFree_independentTwo_card_le_five hTriangle hSmall
  have hSub : U ⊆ A := tenAnchorUniqueLink ha
  have hPart := card_sdiff_add_card_inter A U
  rw [inter_eq_right.mpr hSub] at hPart
  change W.card + U.card = A.card at hPart
  change A.card ≤ U.card + 5
  omega

/-- With three occupied slots, no two remaining link vertices can be
nonadjacent; the triangle-free link then has at most two remaining vertices. -/
theorem ten_anchor_link_le_unique_add_two {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hOccupied : 3 ≤ (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card) :
    (tenAnchorLink (G := G) I a).card ≤
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card + 2 := by
  classical
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  have hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3 := by
    intro S hS hC
    exact ten_anchor_link_triangle_free hClique (hS.trans (coe_subset.mpr sdiff_subset)) hC
  have hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 1 := by
    intro J hJW hInd
    have hb := ten_anchor_link_independent_budget hClique hNo14 hI hSize ha hJW hInd
    omega
  have hWClique : G.IsClique (W : Set (Fin 67)) := by
    intro x hx y hy hne
    by_contra hxy
    have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
      intro b hb c hc _ hbc
      simp only [mem_coe, mem_insert, mem_singleton] at hb hc
      rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
      · exact G.irrefl hbc
      · exact hxy hbc
      · exact hxy hbc.symm
      · exact G.irrefl hbc
    have hSub : ({x, y} : Finset (Fin 67)) ⊆ W := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl <;> assumption
    have hb := hSmall _ hSub hPair
    have hCard : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
    omega
  have hTwo : W.card ≤ 2 := by
    by_contra! hBig
    obtain ⟨T, hTW, hTCard⟩ := exists_subset_card_eq (show 3 ≤ W.card by omega)
    exact hTriangle (coe_subset.mpr hTW) ⟨hWClique.subset (coe_subset.mpr hTW), hTCard⟩
  have hSub : U ⊆ A := tenAnchorUniqueLink ha
  have hPart := card_sdiff_add_card_inter A U
  rw [inter_eq_right.mpr hSub] at hPart
  change W.card + U.card = A.card at hPart
  change A.card ≤ U.card + 2
  omega

/-- With four occupied slots, the entire link is the ordinary-unique fiber. -/
theorem ten_anchor_link_le_unique {I : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hOccupied : 4 ≤ (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card) :
    (tenAnchorLink (G := G) I a).card ≤
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card := by
  classical
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  have hEmpty : W = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hSingleton : G.IsIndepSet ({x} : Finset (Fin 67)) := by
      intro y hy z hz hne _
      simp only [mem_coe, mem_singleton] at hy hz
      exact hne (hy.trans hz.symm)
    have hSub : ({x} : Finset (Fin 67)) ⊆ W := singleton_subset_iff.mpr hx
    have hb := ten_anchor_link_independent_budget hClique hNo14 hI hSize ha hSub hSingleton
    simp only [card_singleton] at hb
    omega
  have hSub : U ⊆ A := tenAnchorUniqueLink ha
  have hPart := card_sdiff_add_card_inter A U
  rw [inter_eq_right.mpr hSub] at hPart
  change W.card + U.card = A.card at hPart
  rw [hEmpty, card_empty] at hPart
  change A.card ≤ U.card
  omega

/-- Explicit form of the external Ramsey input R(3,5) ≤ 14. -/
def RamseyThreeFiveOnFourteen : Prop :=
  ∀ J : SimpleGraph (Fin 14), J.CliqueFree 3 → ¬ Jᶜ.CliqueFree 5

theorem triangleFree_independentFour_card_le_thirteen {n : Nat} {G : SimpleGraph (Fin n)}
    {W : Finset (Fin n)}
    (hRamsey : RamseyThreeFiveOnFourteen) (hTriangle : G.CliqueFreeOn (W : Set (Fin n)) 3)
    (hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 4) : W.card ≤ 13 := by
  classical
  by_contra! hLarge
  obtain ⟨S, hSW, hSize⟩ := exists_subset_card_eq (show 14 ≤ W.card by omega)
  let e : S ≃ Fin 14 := Fintype.equivFinOfCardEq (by simpa using hSize)
  let f : Fin 14 ↪ Fin n := e.symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hTriangle14 : (G.comap f).CliqueFree 3 := by
    intro T hT
    have hTG := hT.map.mono (map_comap_le f G)
    apply hTriangle ?_ hTG
    intro x hx
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact hSW (e.symm i).property
  have hNoFive : (G.comap f)ᶜ.CliqueFree 5 := by
    intro T hT
    have hIndT : (G.comap f).IsIndepSet T := by
      simpa only [isClique_compl] using hT.1
    have hIndMap : G.IsIndepSet (T.map f) := by
      intro x hx y hy hne hxy
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
      exact hIndT hi hj (fun he => hne (congrArg f he)) hxy
    have hMapSub : T.map f ⊆ W := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := mem_map.mp hx
      exact hSW (e.symm i).property
    have hb := hSmall (T.map f) hMapSub hIndMap
    rw [card_map, hT.2] at hb
    omega
  exact hRamsey (G.comap f) hTriangle14 hNoFive

/-- The unconditioned link cap, with R(3,5) ≤ 14 made explicit. -/
theorem ten_anchor_link_le_unique_add_thirteen {I : Finset (Fin 67)} {a : Fin 67}
    (hRamsey : RamseyThreeFiveOnFourteen)
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I) :
    (tenAnchorLink (G := G) I a).card ≤
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card + 13 := by
  classical
  let A := tenAnchorLink (G := G) I a
  let U := ordinaryUnique (G := G) I (residue (G := G) I) a
  let W := A \ U
  have hTriangle : G.CliqueFreeOn (W : Set (Fin 67)) 3 := by
    intro S hS hC
    exact ten_anchor_link_triangle_free hClique (hS.trans (coe_subset.mpr sdiff_subset)) hC
  have hSmall : ∀ J ⊆ W, G.IsIndepSet J → J.card ≤ 4 := by
    intro J hJW hInd
    have hb := ten_anchor_link_independent_budget hClique hNo14 hI hSize ha hJW hInd
    omega
  have hThirteen := triangleFree_independentFour_card_le_thirteen hRamsey hTriangle hSmall
  have hSub : U ⊆ A := tenAnchorUniqueLink ha
  have hPart := card_sdiff_add_card_inter A U
  rw [inter_eq_right.mpr hSub] at hPart
  change W.card + U.card = A.card at hPart
  change A.card ≤ U.card + 13
  omega

/-- The conditioned link bound, indexed by private count `p` and
ordinary-unique count `q`. -/
def tenAnchorConditionedLinkCap (p q : Nat) : Nat :=
  if p + q = 0 then 13 else if p + q = 1 then q + 8 else
    if p + q = 2 then q + 5 else if p + q = 3 then q + 2 else q

theorem ten_anchor_conditioned_link_cap {I : Finset (Fin 67)} {a : Fin 67}
    (hRamsey : RamseyThreeFiveOnFourteen)
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (_hLocal : OrdinaryLocal G I) (hSize : I.card = 10) (ha : a ∈ I) :
    (tenAnchorLink (G := G) I a).card ≤ tenAnchorConditionedLinkCap
      (privateGroup (G := G) I a).card
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card := by
  let p := (privateGroup (G := G) I a).card
  let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
  change (tenAnchorLink (G := G) I a).card ≤ tenAnchorConditionedLinkCap p q
  by_cases h0 : p + q = 0
  · have h := ten_anchor_link_le_unique_add_thirteen hRamsey hClique hNo14 hI hSize ha
    simp only [tenAnchorConditionedLinkCap, h0, if_true]
    change (tenAnchorLink (G := G) I a).card ≤ q + 13 at h
    omega
  · by_cases h1 : p + q = 1
    · have h := ten_anchor_link_le_unique_add_eight hClique hNo14 hI hSize ha (by change 1 ≤ p + q; omega)
      change (tenAnchorLink (G := G) I a).card ≤ q + 8 at h
      unfold tenAnchorConditionedLinkCap
      split_ifs; omega
    · by_cases h2 : p + q = 2
      · have h := ten_anchor_link_le_unique_add_five hClique hNo14 hI hSize ha (by change 2 ≤ p + q; omega)
        change (tenAnchorLink (G := G) I a).card ≤ q + 5 at h
        unfold tenAnchorConditionedLinkCap
        split_ifs; omega
      · by_cases h3 : p + q = 3
        · have h := ten_anchor_link_le_unique_add_two hClique hNo14 hI hSize ha (by change 3 ≤ p + q; omega)
          change (tenAnchorLink (G := G) I a).card ≤ q + 2 at h
          unfold tenAnchorConditionedLinkCap
          split_ifs; omega
        · have h := ten_anchor_link_le_unique hClique hNo14 hI hSize ha (by change 4 ≤ p + q; omega)
          change (tenAnchorLink (G := G) I a).card ≤ q at h
          unfold tenAnchorConditionedLinkCap
          split_ifs; omega

/-- Explicit values used by the ten-anchor arithmetic table. -/
theorem ten_anchor_conditioned_cap_values :
    (tenAnchorConditionedLinkCap 0 0, tenAnchorConditionedLinkCap 0 1, tenAnchorConditionedLinkCap 0 2) = (13, 9, 7) ∧
    (tenAnchorConditionedLinkCap 1 0, tenAnchorConditionedLinkCap 1 1, tenAnchorConditionedLinkCap 1 2) = (8, 6, 4) ∧
    (tenAnchorConditionedLinkCap 2 0, tenAnchorConditionedLinkCap 2 1, tenAnchorConditionedLinkCap 2 2) = (5, 3, 2) ∧
    (tenAnchorConditionedLinkCap 3 0, tenAnchorConditionedLinkCap 3 1) = (2, 1) ∧
    tenAnchorConditionedLinkCap 4 0 = 0 := by decide +kernel

end Erdos151.Order67
