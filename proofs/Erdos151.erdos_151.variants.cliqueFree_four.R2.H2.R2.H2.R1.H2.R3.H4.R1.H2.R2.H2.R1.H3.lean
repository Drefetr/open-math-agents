import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# The three residual outsiders at twelve anchors

Each pair in the residual triangle leaves at least two unused private places
among its common anchors. The three sets of common anchors are disjoint,
so at most 18 outsiders have one bare contact. The capped sum is at least 86.
-/

namespace Erdos151.TwelveAnchorResidue

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- All common-neighbor witnesses are taken in the ambient graph `G`. -/
def Bare {n : ℕ} (G : SimpleGraph (Fin n)) (u v : Fin n) : Prop :=
  G.Adj u v ∧ ¬ ∃ w, G.Adj w u ∧ G.Adj w v

/-- The number of bare contacts from `v` into `I`. -/
noncomputable def bareContacts (G : SimpleGraph (Fin n)) (I : Finset (Fin n)) (v : Fin n) : ℕ := by
  classical
  exact (I.filter (Bare G v)).card

/-- The capped contact sum plus the number of one-contact outsiders is twice the
number of outsiders with a bare contact. -/
theorem effective_sum_add_bare_private_count (I : Finset (Fin n)) :
    (∑ y ∈ univ \ I, min (bareContacts G I y) 2) +
        ((univ \ I).filter fun y => bareContacts G I y = 1).card =
      2 * ((univ \ I).filter fun y => bareContacts G I y ≠ 0).card := by
  classical
  let O := univ \ I
  have hOne : ((O.filter fun y => bareContacts G I y = 1).card) =
      ∑ y ∈ O, if bareContacts G I y = 1 then 1 else 0 := by
    rw [← sum_filter]
    simp
  have hTwo : 2 * ((O.filter fun y => bareContacts G I y ≠ 0).card) =
      ∑ y ∈ O, if bareContacts G I y ≠ 0 then 2 else 0 := by
    rw [← sum_filter]
    simp [Nat.mul_comm]
  change (∑ y ∈ O, min (bareContacts G I y) 2) + _ = _
  rw [hOne, hTwo, ← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  by_cases hZero : bareContacts G I y = 0
  · simp [hZero]
  · by_cases hOne : bareContacts G I y = 1
    · simp [hOne]
    · rw [if_neg hOne, if_pos hZero]
      omega

/-- A safe set contains neither a triangle nor an ambient bare edge. -/
def Safe {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
    ∀ a ∈ S, ∀ b ∈ S, ¬ Bare G a b

private theorem bare_symm {x y : Fin n} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

private theorem safe_insert {B : Finset (Fin n)} {v : Fin n} (hB : Safe G B)
    (hbare : ∀ u ∈ B, ¬ Bare G v u)
    (htriangle : ∀ x ∈ B, ∀ y ∈ B, ¬ (G.Adj v x ∧ G.Adj v y ∧ G.Adj x y)) :
    Safe G (insert v B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB <;>
      rcases mem_insert.mp hc with rfl | hcB
    · exact G.irrefl hab
    · exact G.irrefl hab
    · exact G.irrefl hac
    · exact htriangle b hbB c hcB ⟨hab, hac, hbc⟩
    · exact G.irrefl hbc
    · exact htriangle a haB c hcB ⟨hab.symm, hbc, hac⟩
    · exact htriangle a haB b hbB ⟨hac.symm, hbc.symm, hab⟩
    · exact hB.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB
    · exact G.irrefl hab.1
    · exact hbare b hbB hab
    · exact hbare a haB (bare_symm hab)
    · exact hB.2 a haB b hbB hab

private theorem safe_union_of_independent {A P : Finset (Fin n)}
    (hA : G.IsIndepSet (A : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hbare : ∀ u ∈ A, ∀ p ∈ P, ¬ Bare G u p) : Safe G (A ∪ P) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb <;>
      rcases mem_union.mp hc with hc | hc <;>
      first
      | exact hA ha hb hab.ne hab
      | exact hA ha hc hac.ne hac
      | exact hA hb hc hbc.ne hbc
      | exact hP ha hb hab.ne hab
      | exact hP ha hc hac.ne hac
      | exact hP hb hc hbc.ne hbc
  · intro a ha b hb hab
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact hA ha hb hab.1.ne hab.1
    · exact hbare a ha b hb hab
    · exact hbare b hb a ha (bare_symm hab)
    · exact hP ha hb hab.1.ne hab.1

private theorem safe_of_independent {S : Finset (Fin n)}
    (hS : G.IsIndepSet (S : Set (Fin n))) : Safe G S := by
  constructor
  · rintro a ha b hb _ _ ⟨hab, _, _⟩
    exact hS ha hb hab.ne hab
  · intro a ha b hb hab
    exact hS ha hb hab.1.ne hab.1

/-- Outsiders with the same sole ambient bare contact can replace that anchor. -/
theorem bare_private_card_le {I P : Finset (Fin n)} {i : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hi : i ∈ I)
    (hIP : Disjoint I P)
    (hprivate : ∀ p ∈ P, Bare G i p ∧ ∀ j ∈ I.erase i, ¬ Bare G j p) :
    P.card ≤ 14 - I.card := by
  have hA : G.IsIndepSet ((I.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hP : G.IsIndepSet (P : Set (Fin n)) := by
    intro p hp q hq _ hpq
    exact (hprivate p hp).1.2 ⟨q, (hprivate q hq).1.1.symm, hpq.symm⟩
  have hsafe : Safe G (I.erase i ∪ P) :=
    safe_union_of_independent hA hP (fun j hj p hp => (hprivate p hp).2 j hj)
  have hbound := hNo14 _ hsafe
  rw [card_union_of_disjoint (hIP.mono_left (erase_subset i I)), card_erase_of_mem hi] at hbound
  omega

/-- In a four-clique-free graph, at most three outsiders can have no ambient bare
contact with an independent twelve-set. -/
theorem bare_residual_card_le_three_of_independent_twelve {I R : Finset (Fin n)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 12) (hIR : Disjoint I R)
    (hbare : ∀ i ∈ I, ∀ r ∈ R, ¬ Bare G i r) : R.card ≤ 3 := by
  classical
  have hclique : G.IsClique (R : Set (Fin n)) := by
    intro x hx y hy hne
    by_contra hxy
    have hpair : G.IsIndepSet (({x, y} : Finset (Fin n)) : Set (Fin n)) := by
      intro a ha b hb _
      change a ∈ ({x, y} : Finset (Fin n)) at ha
      change b ∈ ({x, y} : Finset (Fin n)) at hb
      simp only [mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact G.irrefl
      · exact hxy
      · exact fun h => hxy h.symm
      · exact G.irrefl
    have hsub : ({x, y} : Finset (Fin n)) ⊆ R := by
      intro v hv
      simp only [mem_insert, mem_singleton] at hv
      rcases hv with rfl | rfl
      · exact hx
      · exact hy
    have hsafe := safe_union_of_independent hI hpair (fun i hi v hv => hbare i hi v (hsub hv))
    have hbound := hNo14 _ hsafe
    rw [card_union_of_disjoint (hIR.mono_right hsub), hcard] at hbound
    simp [hne] at hbound
  by_contra! hlarge
  obtain ⟨T, hTR, hT⟩ := exists_subset_card_eq (show 4 ≤ R.card by omega)
  exact hG T ⟨hclique.subset hTR, hT⟩

private theorem safe_union_of_no_cross_triangle {A B : Finset (Fin n)}
    (hA : Safe G A) (hB : Safe G B)
    (hbare : ∀ a ∈ A, ∀ b ∈ B, ¬ Bare G a b)
    (hAAB : ∀ a ∈ A, ∀ a' ∈ A, ∀ b ∈ B, ¬ (G.Adj a a' ∧ G.Adj a b ∧ G.Adj a' b))
    (hBBA : ∀ b ∈ B, ∀ b' ∈ B, ∀ a ∈ A, ¬ (G.Adj b b' ∧ G.Adj b a ∧ G.Adj b' a)) :
    Safe G (A ∪ B) := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB <;>
      rcases mem_union.mp hc with hcA | hcB
    · exact hA.1 a haA b hbA c hcA ⟨hab, hac, hbc⟩
    · exact hAAB a haA b hbA c hcB ⟨hab, hac, hbc⟩
    · exact hAAB a haA c hcA b hbB ⟨hac, hab, hbc.symm⟩
    · exact hBBA b hbB c hcB a haA ⟨hbc, hab.symm, hac.symm⟩
    · exact hAAB b hbA c hcA a haB ⟨hbc, hab.symm, hac.symm⟩
    · exact hBBA a haB c hcB b hbA ⟨hac, hab, hbc.symm⟩
    · exact hBBA a haB b hbB c hcA ⟨hab, hac, hbc⟩
    · exact hB.1 a haB b hbB c hcB ⟨hab, hac, hbc⟩
  · intro a ha b hb hab
    rcases mem_union.mp ha with haA | haB <;> rcases mem_union.mp hb with hbA | hbB
    · exact hA.2 a haA b hbA hab
    · exact hbare a haA b hbB hab
    · exact hbare b hbA a haB (bare_symm hab)
    · exact hB.2 a haB b hbB hab

private theorem safe_of_triangle_free_with_common_neighbor {R : Finset (Fin n)} {u : Fin n}
    (htriangle : G.CliqueFreeOn (R : Set (Fin n)) 3) (hlink : ∀ r ∈ R, G.Adj u r) :
    Safe G R := by
  constructor
  · rintro a ha b hb c hc ⟨hab, hac, hbc⟩
    have hclique : G.IsNClique 3 ({a, b, c} : Finset (Fin n)) :=
      is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩
    refine htriangle ?_ hclique
    intro d hd
    change d ∈ ({a, b, c} : Finset (Fin n)) at hd
    simp only [mem_insert, mem_singleton] at hd
    rcases hd with rfl | rfl | rfl <;> assumption
  · intro a ha b hb hab
    exact hab.2 ⟨u, hlink a ha, hlink b hb⟩

open Classical in
/-- Below the target 84, the residual has size two or three. In the former case
at least eleven anchors have full bare-private groups; in the latter at least nine do. -/
theorem twelve_anchor_shortfall_forces_saturated_groups
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4)
    (hNo14 : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧
      ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S)
    (hInd : G.IsIndepSet I) (hCard : I.card = 12) :
    let outside := univ \ I
    let residual := outside.filter fun x => bareContacts G I x = 0
    let privateVertices := outside.filter fun x => bareContacts G I x = 1
    let saturated := I.filter fun a => (privateVertices.filter fun x => Bare G x a).card = 2
    let effective := ∑ x ∈ outside, min (bareContacts G I x) 2
    effective + privateVertices.card + 2 * residual.card = 110 ∧
      80 ≤ effective ∧
      (effective ≤ 83 →
        (residual.card = 2 ∧ 23 ≤ privateVertices.card ∧ 11 ≤ saturated.card) ∨
        (residual.card = 3 ∧ 21 ≤ privateVertices.card ∧ 9 ≤ saturated.card)) := by
  classical
  intro O R P D E
  have hSafe (S : Finset (Fin 67)) (hs : Safe G S) : S.card ≤ 13 := by
    by_contra! h
    exact hNo14 ⟨S, h, (Erdos151.Pack_Clique151Pivot_good_iff_free hG S).mp hs⟩
  have hOutside : O.card = 55 := by
    have h := card_sdiff_add_card_eq_card (subset_univ I)
    change O.card + I.card = _ at h
    simp only [card_univ, Fintype.card_fin, hCard] at h
    omega
  have hIR : Disjoint I R := by
    refine disjoint_left.mpr fun x hi hx => ?_
    exact (mem_sdiff.mp (mem_filter.mp hx).1).2 hi
  have hResidual : R.card ≤ 3 := by
    apply bare_residual_card_le_three_of_independent_twelve hG hSafe hInd hCard hIR
    intro a ha x hx hax
    have hz := (mem_filter.mp hx).2
    have hp : 0 < (I.filter (Bare G x)).card :=
      card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, bare_symm hax⟩⟩
    change bareContacts G I x = 0 at hz
    change 0 < bareContacts G I x at hp
    omega
  let F (a : Fin 67) := P.filter fun x => Bare G x a
  have hFiber (a : Fin 67) (ha : a ∈ I) : (F a).card ≤ 2 := by
    have hDisj : Disjoint I (F a) := by
      refine disjoint_left.mpr fun x hi hx => ?_
      exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hx).1).1).2 hi
    have hPrivate (x : Fin 67) (hx : x ∈ F a) :
        Bare G a x ∧ ∀ j ∈ I.erase a, ¬ Bare G j x := by
      obtain ⟨hxP, hxa⟩ := mem_filter.mp hx
      have hone : (I.filter (Bare G x)).card = 1 := (mem_filter.mp hxP).2
      obtain ⟨u, hu⟩ := card_eq_one.mp hone
      have same (j : Fin 67) (hj : j ∈ I) (hxj : Bare G x j) : j = u := by
        have hm := mem_filter.mpr ⟨hj, hxj⟩
        exact mem_singleton.mp (hu ▸ hm)
      refine ⟨bare_symm hxa, ?_⟩
      intro j hj hjx
      exact (mem_erase.mp hj).1
        ((same j (mem_of_mem_erase hj) (bare_symm hjx)).trans (same a ha hxa).symm)
    simpa [hCard] using bare_private_card_le hSafe hInd ha hDisj hPrivate
  have hCount : ∑ a ∈ I, (F a).card = P.card := by
    calc
      ∑ a ∈ I, (F a).card = ∑ x ∈ P, (I.filter (Bare G x)).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := I) (t := P) (fun a x => Bare G x a)
      _ = ∑ _x ∈ P, 1 := sum_congr rfl fun x hx => (mem_filter.mp hx).2
      _ = P.card := by simp
  have hPrivate : P.card ≤ I.card + D.card := by
    rw [← hCount]
    calc
      ∑ a ∈ I, (F a).card ≤ ∑ a ∈ I, (1 + if (F a).card = 2 then 1 else 0) := by
        apply sum_le_sum
        intro a ha
        have := hFiber a ha
        split <;> omega
      _ = I.card + D.card := by
        rw [sum_add_distrib, ← sum_filter]
        simp [D, F]
  have hSat : D.card ≤ I.card := card_le_card (filter_subset _ I)
  have hParts := card_filter_add_card_filter_not (s := O)
    (fun x => bareContacts G I x = 0)
  have hTotal := effective_sum_add_bare_private_count (G := G) I
  change E + P.card = 2 * (O.filter fun x => bareContacts G I x ≠ 0).card at hTotal
  change R.card + (O.filter fun x => bareContacts G I x ≠ 0).card = O.card at hParts
  refine ⟨by omega, by omega, ?_⟩
  intro hShort
  by_cases hTwo : R.card = 2
  · exact Or.inl ⟨hTwo, by omega, by omega⟩
  · exact Or.inr ⟨by omega, by omega, by omega⟩

/-- If the outsiders whose sole bare anchor is `i` fill all remaining places
in a thirteen-set after deleting `i`, every further outsider with zero bare
anchor contacts has an ordinary edge into the group and misses `i`. -/
theorem saturated_private_group_forces_cross_edge
    {n : ℕ} {G : SimpleGraph (Fin n)} {I P : Finset (Fin n)} {i x : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hi : i ∈ I) (hIP : Disjoint I P)
    (hPrivate : ∀ p ∈ P, Bare G i p ∧ ∀ j ∈ I.erase i, ¬ Bare G j p)
    (hFull : I.card + P.card = 14) (hx : x ∉ I) (hZero : ∀ j ∈ I, ¬ Bare G j x) :
    (∃ p ∈ P, G.Adj x p) ∧ ¬ G.Adj x i := by
  classical
  have hTouch : ∃ p ∈ P, G.Adj x p := by
    by_contra! hMiss
    have hxP : x ∉ P := fun h => hZero i hi (hPrivate x h).1
    have hA : G.IsIndepSet ((I.erase i : Finset (Fin n)) : Set (Fin n)) :=
      hI.mono (erase_subset i I)
    have hNew : G.IsIndepSet ((insert x P : Finset (Fin n)) : Set (Fin n)) := by
      intro p hp q hq hpq hEdge
      rcases mem_insert.mp hp with hpx | hpIn
      · subst p
        exact hMiss q (mem_of_mem_insert_of_ne hq hpq.symm) hEdge
      · rcases mem_insert.mp hq with hqx | hqIn
        · subst q
          exact hMiss p hpIn hEdge.symm
        · exact (hPrivate p hpIn).1.2 ⟨q, (hPrivate q hqIn).1.1.symm, hEdge.symm⟩
    have hSafe : Safe G (I.erase i ∪ insert x P) := by
      apply safe_union_of_independent hA hNew
      intro j hj p hp
      rcases mem_insert.mp hp with rfl | hp
      · exact hZero j (mem_of_mem_erase hj)
      · exact (hPrivate p hp).2 j hj
    have hDisj : Disjoint (I.erase i) (insert x P) := by
      apply Finset.disjoint_left.mpr
      intro v hv hv'
      rcases mem_insert.mp hv' with rfl | hP
      · exact hx (mem_of_mem_erase hv)
      · exact Finset.disjoint_left.mp hIP (mem_of_mem_erase hv) hP
    have hBound := hNo14 _ hSafe
    rw [card_union_of_disjoint hDisj, card_insert_of_notMem hxP, card_erase_of_mem hi] at hBound
    have hPos := card_pos.mpr ⟨i, hi⟩
    omega
  refine ⟨hTouch, ?_⟩
  obtain ⟨p, hp, hxp⟩ := hTouch
  exact fun hxi => (hPrivate p hp).1.2 ⟨x, hxi, hxp⟩

/-- Any two distinct zero-contact outsiders must be adjacent; otherwise they
extend the twelve independent anchors to a safe fourteen-set. -/
theorem bare_residual_isClique_of_independent_twelve {I R : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hcard : I.card = 12) (hIR : Disjoint I R)
    (hbare : ∀ i ∈ I, ∀ r ∈ R, ¬ Bare G i r) : G.IsClique (R : Set (Fin n)) := by
  classical
  intro x hx y hy hne
  by_contra hxy
  have hpair : G.IsIndepSet (({x, y} : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb _
    change a ∈ ({x, y} : Finset (Fin n)) at ha
    change b ∈ ({x, y} : Finset (Fin n)) at hb
    simp only [mem_insert, mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact G.irrefl
    · exact hxy
    · exact fun h => hxy h.symm
    · exact G.irrefl
  have hsub : ({x, y} : Finset (Fin n)) ⊆ R := by
    intro v hv
    simp only [mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hx
    · exact hy
  have hsafe := safe_union_of_independent hI hpair (fun i hi v hv => hbare i hi v (hsub hv))
  have hbound := hNo14 _ hsafe
  rw [card_union_of_disjoint (hIR.mono_right hsub), hcard] at hbound
  simp [hne] at hbound

/-- Each residual pair has an ordinary common anchor. Its edge is nonbare
because the third vertex of the residual triangle witnesses it. -/
theorem residual_triangle_pair_has_common_anchor {I R : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hCard : I.card = 12)
    (hR : G.IsNClique 3 R) (hIR : Disjoint I R)
    (hZero : ∀ a ∈ I, ∀ x ∈ R, ¬ Bare G a x)
    {x y : Fin n} (hx : x ∈ R) (hy : y ∈ R) (hxy : x ≠ y) :
    ∃ a ∈ I, G.Adj x a ∧ G.Adj y a := by
  classical
  by_contra! hMiss
  let Y : Finset (Fin n) := {x, y}
  have hY : Y ⊆ R := by
    intro v hv
    simp only [Y, mem_insert, mem_singleton] at hv
    rcases hv with rfl | rfl <;> assumption
  have hYcard : Y.card = 2 := by simp [Y, hxy]
  obtain ⟨z, hz, hzY⟩ : ∃ z ∈ R, z ∉ Y := by
    by_contra! h
    have h := card_le_card (show R ⊆ Y from h)
    rw [hR.card_eq, hYcard] at h
    omega
  have hPair : Safe G Y := by
    apply safe_of_triangle_free_with_common_neighbor (u := z)
    · intro T ht hc
      have h := card_le_card (show T ⊆ Y from ht)
      rw [hc.card_eq, hYcard] at h
      omega
    · intro v hv
      exact hR.isClique hz (hY hv) (fun e => hzY (e ▸ hv))
  have hUnion : Safe G (I ∪ Y) := by
    apply safe_union_of_no_cross_triangle (safe_of_independent hI) hPair
    · exact fun a ha v hv => hZero a ha v (hY hv)
    · rintro a ha b hb _ _ ⟨hab, _⟩
      exact hI ha hb hab.ne hab
    · rintro v hv w hw a ha ⟨hvw, hva, hwa⟩
      simp only [Y, mem_insert, mem_singleton] at hv hw
      rcases hv with rfl | rfl <;> rcases hw with rfl | rfl
      · exact hvw.ne rfl
      · exact hMiss a ha hva hwa
      · exact hMiss a ha hwa hva
      · exact hvw.ne rfl
  have h := hNo14 _ hUnion
  rw [card_union_of_disjoint (hIR.mono_right hY), hCard, hYcard] at h
  omega

/-- If two zero-contact outsiders share only the anchor `a`, there is no outsider
whose only bare contact with the independent twelve-set is `a`. -/
theorem residual_pair_unique_anchor_forbids_private
    {n : ℕ} {G : SimpleGraph (Fin n)} {I : Finset (Fin n)} {x y a p : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hCard : I.card = 12) (ha : a ∈ I)
    (hx : x ∉ I) (hy : y ∉ I) (hne : x ≠ y)
    (hZeroX : ∀ j ∈ I, ¬ Bare G j x) (hZeroY : ∀ j ∈ I, ¬ Bare G j y)
    (hxa : G.Adj x a) (hya : G.Adj y a)
    (hOnly : ∀ j ∈ I, G.Adj x j → G.Adj y j → j = a)
    (hp : p ∉ I) (hap : Bare G a p) (hPrivate : ∀ j ∈ I.erase a, ¬ Bare G j p) :
    False := by
  classical
  let A := I.erase a
  have hA : G.IsIndepSet (A : Set (Fin n)) := hI.mono (erase_subset a I)
  have hSafeX : Safe G (insert x A) := by
    apply safe_insert (safe_of_independent hA)
    · exact fun j hj h => hZeroX j (mem_of_mem_erase hj) (bare_symm h)
    · exact fun j hj k hk ⟨_, _, hjk⟩ => hA hj hk hjk.ne hjk
  have hSafeXY : Safe G (insert y (insert x A)) := by
    apply safe_insert hSafeX
    · intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact fun h => h.2 ⟨a, hya.symm, hxa.symm⟩
      · exact fun h => hZeroY j (mem_of_mem_erase hj) (bare_symm h)
    · rintro j hj k hk ⟨hyj, hyk, hjk⟩
      rcases mem_insert.mp hj with hjx | hjA <;> rcases mem_insert.mp hk with hkx | hkA
      · exact hjk.ne (hjx.trans hkx.symm)
      · exact ne_of_mem_erase hkA (hOnly k (mem_of_mem_erase hkA) (hjx ▸ hjk) hyk)
      · exact ne_of_mem_erase hjA (hOnly j (mem_of_mem_erase hjA) (hkx ▸ hjk.symm) hyj)
      · exact hA hjA hkA hjk.ne hjk
  have hpx : ¬ G.Adj p x := fun h => hap.2 ⟨x, hxa, h.symm⟩
  have hpy : ¬ G.Adj p y := fun h => hap.2 ⟨y, hya, h.symm⟩
  have retained {j : Fin n} (hj : j ∈ insert y (insert x A)) (hpj : G.Adj p j) : j ∈ A :=
    mem_of_mem_insert_of_ne
      (mem_of_mem_insert_of_ne hj (fun e => hpy (e ▸ hpj)))
      (fun e => hpx (e ▸ hpj))
  have hSafe : Safe G (insert p (insert y (insert x A))) := by
    apply safe_insert hSafeXY
    · exact fun j hj h => hPrivate j (retained hj h.1) (bare_symm h)
    · exact fun j hj k hk ⟨hpj, hpk, hjk⟩ =>
        hA (retained hj hpj) (retained hk hpk) hjk.ne hjk
  have hxp : x ≠ p := fun e => hZeroX a ha (e ▸ hap)
  have hyp : y ≠ p := fun e => hZeroY a ha (e ▸ hap)
  have hSize : (insert p (insert y (insert x A))).card = 14 := by
    simp [A, hxp.symm, hyp.symm, hne.symm, hx, hy, hp, card_erase_of_mem ha, hCard]
  have hBound := hNo14 _ hSafe
  omega

open Classical in
/-- With three residual outsiders, twelve independent anchors have at most eighteen
one-contact outsiders and their capped bare-contact sum is at least 86. -/
theorem twelve_anchor_three_residual_private_and_effective_bounds
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4)
    (hNo14 : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧
      ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S)
    (hI : G.IsIndepSet I) (hCard : I.card = 12) :
    let O := univ \ I
    let R := O.filter fun x => bareContacts G I x = 0
    let P := O.filter fun x => bareContacts G I x = 1
    R.card = 3 → P.card ≤ 18 ∧ 86 ≤ ∑ x ∈ O, min (bareContacts G I x) 2 := by
  classical
  intro O R P hThree
  let F (i : Fin 67) := P.filter fun x => Bare G x i
  let D := I.filter fun i => (F i).card = 2
  have hSafe (S : Finset (Fin 67)) (hs : Safe G S) : S.card ≤ 13 := by
    by_contra! h
    exact hNo14 ⟨S, h, (Erdos151.Pack_Clique151Pivot_good_iff_free hG S).mp hs⟩
  have hROut {x : Fin 67} (hx : x ∈ R) : x ∉ I :=
    (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hPOut {x : Fin 67} (hx : x ∈ P) : x ∉ I :=
    (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hZero {x : Fin 67} (hx : x ∈ R) (i : Fin 67) (hi : i ∈ I) : ¬ Bare G i x := by
    intro h
    have hz : (I.filter (Bare G x)).card = 0 := (mem_filter.mp hx).2
    have hp : 0 < (I.filter (Bare G x)).card :=
      card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, bare_symm h⟩⟩
    omega
  have hPrivate {x i : Fin 67} (hx : x ∈ P) (hi : i ∈ I) (hxi : Bare G x i) :
      Bare G i x ∧ ∀ j ∈ I.erase i, ¬ Bare G j x := by
    have hone : (I.filter (Bare G x)).card = 1 := (mem_filter.mp hx).2
    refine ⟨bare_symm hxi, ?_⟩
    intro j hj hjx
    exact ne_of_mem_erase hj (card_le_one_iff.mp hone.le
      (mem_filter.mpr ⟨mem_of_mem_erase hj, bare_symm hjx⟩)
      (mem_filter.mpr ⟨hi, hxi⟩))
  have hAvoid {r a : Fin 67} (hr : r ∈ R) (ha : a ∈ D) : ¬ G.Adj r a := by
    obtain ⟨haI, haFull⟩ := mem_filter.mp ha
    have hDisj : Disjoint I (F a) := Finset.disjoint_left.mpr fun p hp hf =>
      hPOut (mem_filter.mp hf).1 hp
    have hf : ∀ p ∈ F a, Bare G a p ∧ ∀ j ∈ I.erase a, ¬ Bare G j p :=
      fun p hp => hPrivate (mem_filter.mp hp).1 haI (mem_filter.mp hp).2
    exact (saturated_private_group_forces_cross_edge hSafe hI haI hDisj hf
      (by omega) (hROut hr) (hZero hr)).2
  have hIR : Disjoint I R := disjoint_left.mpr fun _ hi hr => hROut hr hi
  have hRZero : ∀ i ∈ I, ∀ r ∈ R, ¬ Bare G i r := fun i hi _ hr => hZero hr i hi
  have hTriangle : G.IsNClique 3 R :=
    ⟨bare_residual_isClique_of_independent_twelve hSafe hI hCard hIR hRZero, hThree⟩
  let cost (i : Fin 67) := 2 - (F i).card
  let row (u v : Fin 67) := I.filter fun i => G.Adj u i ∧ G.Adj v i
  have hFiber (i : Fin 67) (hi : i ∈ I) : (F i).card ≤ 2 := by
    have hDisj : Disjoint I (F i) := disjoint_left.mpr fun _ hu hf => hPOut (mem_filter.mp hf).1 hu
    have hBound := bare_private_card_le hSafe hI hi hDisj
      (fun p hp => hPrivate (mem_filter.mp hp).1 hi (mem_filter.mp hp).2)
    simpa [hCard] using hBound
  have hRowCost {u v : Fin 67} (hu : u ∈ R) (hv : v ∈ R) (hne : u ≠ v) :
      2 ≤ ∑ i ∈ row u v, cost i := by
    obtain ⟨a, ha, hua, hva⟩ := residual_triangle_pair_has_common_anchor hSafe hI hCard hTriangle
      hIR hRZero hu hv hne
    have haRow : a ∈ row u v := mem_filter.mpr ⟨ha, hua, hva⟩
    by_cases hempty : (F a).card = 0
    · have h := single_le_sum (f := cost) (fun j _ ↦ Nat.zero_le (cost j)) haRow
      simpa [cost, hempty] using h
    obtain ⟨p, hp⟩ := card_pos.mp (Nat.pos_of_ne_zero hempty)
    obtain ⟨hpP, hpa⟩ := mem_filter.mp hp
    obtain ⟨hap, hPriv⟩ := hPrivate hpP ha hpa
    have hMore : ∃ b ∈ row u v, b ≠ a := by
      by_contra h
      have hOnly (j : Fin 67) (hj : j ∈ I) (huj : G.Adj u j) (hvj : G.Adj v j) : j = a :=
        Classical.byContradiction fun hne' => h ⟨j, mem_filter.mpr ⟨hj, huj, hvj⟩, hne'⟩
      exact residual_pair_unique_anchor_forbids_private hSafe hI hCard ha (hROut hu) (hROut hv) hne
        (hZero hu) (hZero hv) hua hva hOnly (hPOut hpP) hap hPriv
    obtain ⟨b, hb, hba⟩ := hMore
    have hTwo : 2 ≤ (row u v).card := one_lt_card_iff.mpr ⟨b, a, hb, haRow, hba⟩
    calc
      2 ≤ (row u v).card := hTwo
      _ = ∑ _i ∈ row u v, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro i hi
        obtain ⟨hiI, hui, _⟩ := mem_filter.mp hi
        have hne2 : (F i).card ≠ 2 := fun e => hAvoid hu (mem_filter.mpr ⟨hiI, e⟩) hui
        have hc := hFiber i hiI
        dsimp [cost]
        omega
  obtain ⟨x, y, z, hxy, hxz, hyz, hNamed⟩ := is3Clique_iff.mp hTriangle
  have hx : x ∈ R := by simp [hNamed]
  have hy : y ∈ R := by simp [hNamed]
  have hz : z ∈ R := by simp [hNamed]
  have hNoTriple {i : Fin 67} (hxi : G.Adj x i) (hyi : G.Adj y i) (hzi : G.Adj z i) : False := by
    apply hG _ (hTriangle.insert (a := i) ?_)
    intro j hj
    simp only [hNamed, mem_insert, mem_singleton] at hj
    rcases hj with hj | hj | hj
    · exact hj ▸ hxi.symm
    · exact hj ▸ hyi.symm
    · exact hj ▸ hzi.symm
  have hDisj₁ : Disjoint (row x y) (row x z) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    exact hNoTriple (mem_filter.mp hi).2.1 (mem_filter.mp hi).2.2 (mem_filter.mp hj).2.2
  have hDisj₂ : Disjoint (row x y ∪ row x z) (row y z) := by
    refine disjoint_left.mpr fun i hi hj => ?_
    rcases mem_union.mp hi with hi | hi <;>
      exact hNoTriple (mem_filter.mp hi).2.1 (mem_filter.mp hj).2.1 (mem_filter.mp hj).2.2
  have hSub (u v : Fin 67) : row u v ⊆ I := filter_subset _ _
  have hAll := sum_le_sum_of_subset_of_nonneg
    (union_subset (union_subset (hSub x y) (hSub x z)) (hSub y z))
    (fun i _ _ => Nat.zero_le (cost i))
  rw [sum_union hDisj₂, sum_union hDisj₁] at hAll
  have h₁ := hRowCost hx hy hxy.ne
  have h₂ := hRowCost hx hz hxz.ne
  have h₃ := hRowCost hy hz hyz.ne
  have hSix : 6 ≤ ∑ i ∈ I, cost i := by omega
  have hCount : ∑ i ∈ I, (F i).card = P.card := by
    calc
      _ = ∑ x ∈ P, (I.filter (Bare G x)).card :=
        sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow (s := I) (t := P) (fun i x => Bare G x i)
      _ = ∑ _x ∈ P, 1 := sum_congr rfl fun x hx => (mem_filter.mp hx).2
      _ = _ := by simp
  have hCapacity : ∑ i ∈ I, ((F i).card + cost i) = 24 := by
    calc
      _ = ∑ _i ∈ I, 2 := sum_congr rfl fun i hi => by
        have h := hFiber i hi
        dsimp [cost]
        omega
      _ = _ := by simp [hCard]
  rw [sum_add_distrib, hCount] at hCapacity
  have hAccount := (twelve_anchor_shortfall_forces_saturated_groups hG hNo14 hI hCard).1
  change (∑ x ∈ O, min (bareContacts G I x) 2) + P.card + 2 * R.card = 110 at hAccount
  constructor <;> omega

end Erdos151.TwelveAnchorResidue

open Finset SimpleGraph Erdos151.TwelveAnchorResidue

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1.H3 := by
  classical
  intro G hG _hDeg _hMax hNo14
  dsimp only
  intro I hI _hTerminal hCard
  have contacts_eq (K : Finset (Fin 67)) (x : Fin 67)
      (d : DecidablePred (fun y => G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y)) :
      (@Finset.filter _ _ d K).card = bareContacts G K x := by
    apply congrArg Finset.card
    ext y
    simp only [Finset.mem_filter, Bare]
  simp only [contacts_eq]
  intro hThree _hPrivate _hSaturated
  have h86 := (twelve_anchor_three_residual_private_and_effective_bounds hG hNo14 hI hCard hThree).2
  exact (by decide : 84 ≤ 86).trans h86
