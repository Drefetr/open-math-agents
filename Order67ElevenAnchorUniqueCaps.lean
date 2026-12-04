import Order67ElevenAnchorLinkCaps

/-! Ordinary-unique fibers in an eleven-anchor link. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}

private theorem elevenAnchorBareReverse {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

private theorem elevenAnchorUniqueLink {I : Finset (Fin 67)} {a : Fin 67} (_ha : a ∈ I) :
    ordinaryUnique (G := G) I (residue (G := G) I) a ⊆ tenAnchorLink (G := G) I a := by
  classical
  intro x hx
  obtain ⟨hxR, hxEq⟩ := mem_filter.mp hx
  have haN : a ∈ ordinaryNeighbors (G := G) I x := by rw [hxEq]; simp
  exact mem_filter.mpr ⟨hxR, (mem_ordinaryNeighbors.mp haN).2.symm⟩

private theorem elevenAnchorUniquePrivate {I : Finset (Fin 67)} {a x : Fin 67}
    (hx : x ∈ ordinaryUnique (G := G) I (residue (G := G) I) a) :
    OrdinaryPrivateAt G I a x := by
  have heq := (mem_filter.mp hx).2
  have ha : a ∈ ordinaryNeighbors (G := G) I x := by rw [heq]; simp
  refine ⟨(mem_residue.mp (mem_filter.mp hx).1).1, (mem_ordinaryNeighbors.mp ha).2, ?_⟩
  intro j hj hne hadj
  have hm := mem_ordinaryNeighbors.mpr ⟨hj, hadj⟩
  exact hne (by simpa only [heq, mem_singleton] using hm)

theorem eleven_anchor_link_unique_budget {I J : Finset (Fin 67)} {a : Fin 67}
    (hClique : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hJSub : J ⊆ tenAnchorLink (G := G) I a \ ordinaryUnique (G := G) I (residue (G := G) I) a)
    (hJ : G.IsIndepSet J) :
    J.card + (privateGroup (G := G) I a).card +
      (ordinaryUnique (G := G) I (residue (G := G) I) a).card ≤ 3 := by
  classical
  let P := privateGroup (G := G) I a
  let R := residue (G := G) I
  let U := ordinaryUnique (G := G) I R a
  let A := tenAnchorLink (G := G) I a
  have hUsub : U ⊆ A := elevenAnchorUniqueLink ha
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
      exact residue_misses_anchors hxR b (mem_of_mem_erase hb) (elevenAnchorBareReverse hBare)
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
    card_union_of_disjoint hUJ, card_erase_of_mem ha, hSize] at hBound
  change J.card + P.card + U.card ≤ 3
  omega


/-- The ordinary-unique fiber and private group together use at most three
slots; in particular the unique-count caps are 2,2,1,0. -/
theorem eleven_anchor_unique_caps {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11) (ha : a ∈ I) :
    let p := (privateGroup (G := G) I a).card
    let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
    p + q ≤ 3 ∧ q ≤ 2 ∧ (p = 2 → q ≤ 1) ∧ (p = 3 → q = 0) := by
  classical
  have h := eleven_anchor_link_unique_budget (J := ∅) hG hNo14 hI hSize ha
    (empty_subset _) (by simp)
  simp only [card_empty, zero_add] at h
  have hq := eleven_anchor_unique_le_two hG hLocal ha
  exact ⟨h, hq, by omega, by omega⟩

end Erdos151.Order67
