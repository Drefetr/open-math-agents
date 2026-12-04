import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-!
# Twelve independent dominating anchors at order 67

A bare edge has no common neighbour in the ambient graph. Count the bare edges
from each outsider into the twelve anchors, with each count capped at two.
If the total falls below 84, exactly three outsiders have zero bare contacts.
At least 21 outsiders have a single bare contact and at least nine anchors each
support two of them. The proof uses finite counting and safe-set exchanges.
-/

namespace Erdos151.TwelveAnchorPacking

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

private theorem near_saturated_pair_absurd {I P : Finset (Fin n)} {i x y : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hsize : P.card = 13 - I.card) (hIP : Disjoint I P)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hprivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hxout : x ∉ I ∪ P) (hyout : y ∉ I ∪ P) (hne : x ≠ y)
    (hxP : ∀ p ∈ P, ¬ G.Adj x p) (hyP : ∀ p ∈ P, ¬ G.Adj y p)
    (hxI : ∀ j ∈ I.erase i, ¬ Bare G x j) (hyI : ∀ j ∈ I.erase i, ¬ Bare G y j)
    (hxy : ¬ Bare G x y) (hguard : G.Adj x y → ∀ j ∈ I.erase i, ¬ G.Adj x j) : False := by
  let B := I.erase i ∪ P
  have hA : G.IsIndepSet ((I.erase i : Finset (Fin n)) : Set (Fin n)) := by
    intro a ha b hb hab
    exact hI (mem_of_mem_erase ha) (mem_of_mem_erase hb) hab
  have hB : Safe G B := safe_union_of_independent hA hP hprivate
  have hbare {v : Fin n} (hvI : ∀ j ∈ I.erase i, ¬ Bare G v j)
      (hvP : ∀ p ∈ P, ¬ G.Adj v p) : ∀ z ∈ B, ¬ Bare G v z := by
    intro z hz hbz
    rcases mem_union.mp hz with hz | hz
    · exact hvI z hz hbz
    · exact hvP z hz hbz.1
  have hanchor {v z : Fin n} (hvP : ∀ p ∈ P, ¬ G.Adj v p)
      (hz : z ∈ B) (hadj : G.Adj v z) : z ∈ I.erase i :=
    (mem_union.mp hz).resolve_right (fun hzP => hvP z hzP hadj)
  have htriangle {v : Fin n} (hvP : ∀ p ∈ P, ¬ G.Adj v p) :
      ∀ a ∈ B, ∀ b ∈ B, ¬ (G.Adj v a ∧ G.Adj v b ∧ G.Adj a b) := by
    rintro a ha b hb ⟨hva, hvb, hab⟩
    exact hA (hanchor hvP ha hva) (hanchor hvP hb hvb) hab.ne hab
  have hsafe : Safe G (insert x (insert y B)) := by
    apply safe_insert (safe_insert hB (hbare hyI hyP) (htriangle hyP))
    · intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact hxy
      · exact hbare hxI hxP z hz
    · rintro a ha b hb ⟨hxa, hxb, hab⟩
      rcases mem_insert.mp ha with rfl | haB <;> rcases mem_insert.mp hb with rfl | hbB
      · exact G.irrefl hab
      · exact hguard hxa b (hanchor hxP hbB hxb) hxb
      · exact hguard hxb a (hanchor hxP haB hxa) hxa
      · exact htriangle hxP a haB b hbB ⟨hxa, hxb, hab⟩
  have hsub : B ⊆ I ∪ P := union_subset_union_left (erase_subset i I)
  have hxB : x ∉ B := fun hx => hxout (hsub hx)
  have hyB : y ∉ B := fun hy => hyout (hsub hy)
  have hxnew : x ∉ insert y B := by simp [hne, hxB]
  have hlen := hNo14 _ hsafe
  have hBsize : B.card = I.card - 1 + P.card := by
    dsimp [B]
    rw [card_union_of_disjoint (hIP.mono_left (erase_subset i I)), card_erase_of_mem hi]
  rw [card_insert_of_notMem hxnew, card_insert_of_notMem hyB, hBsize] at hlen
  omega

/-- A near-saturated group admits at most one ordinarily unique residual vertex. If a pair
has an edge, the deleted anchor witnesses that it is nonbare. -/
theorem near_saturated_unique_card_le_one {I P U : Finset (Fin n)} {i : Fin n}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hi : i ∈ I) (hsize : P.card = 13 - I.card) (hIP : Disjoint I P)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hP : G.IsIndepSet (P : Set (Fin n)))
    (hprivate : ∀ j ∈ I.erase i, ∀ p ∈ P, ¬ Bare G j p)
    (hspoke : ∀ p ∈ P, Bare G i p) (hUout : Disjoint U (I ∪ P))
    (hunique : ∀ u ∈ U, G.Adj i u ∧ ∀ j ∈ I.erase i, ¬ G.Adj u j) : U.card ≤ 1 := by
  by_contra! hlarge
  obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp hlarge
  have hmiss {u} (hu : u ∈ U) : ∀ p ∈ P, ¬ G.Adj u p := by
    intro p hp hadj
    exact (hspoke p hp).2 ⟨u, (hunique u hu).1.symm, hadj⟩
  have hnotBare : ¬ Bare G x y := fun hb => hb.2 ⟨i, (hunique x hx).1, (hunique y hy).1⟩
  have hnonbare {u} (hu : u ∈ U) : ∀ j ∈ I.erase i, ¬ Bare G u j :=
    fun j hj hb => (hunique u hu).2 j hj hb.1
  exact near_saturated_pair_absurd hNo14 hi hsize hIP hI hP hprivate
    (disjoint_left.mp hUout hx) (disjoint_left.mp hUout hy) hne
    (hmiss hx) (hmiss hy) (hnonbare hx) (hnonbare hy) hnotBare (fun _ => (hunique x hx).2)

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

/-- Sum the bare-private capacity over the allowed anchors of an independent set. -/
theorem bare_private_card_le_anchor_subset {I A F : Finset (Fin n)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet (I : Set (Fin n))) (hAI : A ⊆ I)
    (hIF : Disjoint I F)
    (hcontact : ∀ x ∈ F, ∃ a ∈ A, Bare G a x ∧ ∀ j ∈ I.erase a, ¬ Bare G j x) :
    F.card ≤ (14 - I.card) * A.card := by
  classical
  let privateAt (a x : Fin n) := Bare G a x ∧ ∀ j ∈ I.erase a, ¬ Bare G j x
  have hLower (x : Fin n) (hx : x ∈ F) : 1 ≤ (A.bipartiteBelow privateAt x).card := by
    obtain ⟨a, ha, hax⟩ := hcontact x hx
    refine card_pos.mpr ⟨a, ?_⟩
    simp only [mem_bipartiteBelow]
    exact ⟨ha, hax⟩
  have hUpper (a : Fin n) (ha : a ∈ A) :
      (F.bipartiteAbove privateAt a).card ≤ 14 - I.card := by
    have hSub : F.bipartiteAbove privateAt a ⊆ F := by
      intro x hx
      simp only [mem_bipartiteAbove] at hx
      exact hx.1
    apply bare_private_card_le hNo14 hI (hAI ha) (hIF.mono_right hSub)
    intro x hx
    simp only [mem_bipartiteAbove, privateAt] at hx
    exact hx.2
  calc
    F.card = ∑ x ∈ F, (1 : ℕ) := by simp
    _ ≤ ∑ x ∈ F, (A.bipartiteBelow privateAt x).card := sum_le_sum hLower
    _ = ∑ a ∈ A, (F.bipartiteAbove privateAt a).card :=
      (sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow privateAt).symm
    _ ≤ ∑ a ∈ A, (14 - I.card) := sum_le_sum hUpper
    _ = (14 - I.card) * A.card := by simp [Nat.mul_comm]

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

open Classical in
/-- Two outsiders with zero bare contacts force effective bare-contact sum at least 84
on twelve independent dominating anchors in an order-67 counterexample. -/
theorem twelve_anchor_effective_ge_84_of_two_residual
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4)
    (hNo14 : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧
      ∀ K, G.IsBigMaximalClique K → ¬ K ⊆ S)
    (hI : G.IsIndepSet I) (hCard : I.card = 12)
    (hDom : ∀ x ∉ I, ∃ i ∈ I, G.Adj x i)
    (hTwo : ((univ \ I).filter fun x => bareContacts G I x = 0).card = 2) :
    84 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 := by
  classical
  by_contra! hShort
  let O := univ \ I
  let R := O.filter fun x => bareContacts G I x = 0
  let P := O.filter fun x => bareContacts G I x = 1
  let F (i : Fin 67) := P.filter fun x => Bare G x i
  let D := I.filter fun i => (F i).card = 2
  change R.card = 2 at hTwo
  obtain ⟨_, _, hCases⟩ := twelve_anchor_shortfall_forces_saturated_groups hG hNo14 hI hCard
  obtain ⟨_, hMany, hFull⟩ : R.card = 2 ∧ 23 ≤ P.card ∧ 11 ≤ D.card := by
    rcases hCases (by omega) with h | ⟨h3, _⟩
    · exact h
    · change R.card = 3 at h3
      omega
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
  have hRem : (I \ D).card ≤ 1 := by
    have h := card_sdiff_add_card_eq_card (show D ⊆ I from filter_subset _ _)
    omega
  obtain ⟨r, hr⟩ := card_pos.mp (show 0 < R.card by omega)
  obtain ⟨a, ha, hra⟩ := hDom r (hROut hr)
  have haRem : a ∈ I \ D := mem_sdiff.mpr ⟨ha, fun h => hAvoid hr h hra⟩
  have hSole {y j : Fin 67} (hy : y ∈ R) (hj : j ∈ I) (hAdj : G.Adj y j) : j = a :=
    card_le_one_iff.mp hRem (mem_sdiff.mpr ⟨hj, fun h => hAvoid hy h hAdj⟩) haRem
  have hAt : ∃ p ∈ P, Bare G p a := by
    by_contra! h
    have hSmall := bare_private_card_le_anchor_subset (A := I.erase a) (F := P)
      hSafe hI (erase_subset a I) (Finset.disjoint_left.mpr (fun x hx hp => hPOut hp hx)) (by
        intro x hx
        have hone : (I.filter (Bare G x)).card = 1 := (mem_filter.mp hx).2
        obtain ⟨j, hj⟩ := card_pos.mp (show 0 < (I.filter (Bare G x)).card by omega)
        obtain ⟨hjI, hxj⟩ := mem_filter.mp hj
        refine ⟨j, mem_erase.mpr ⟨fun e => h x hx (e ▸ hxj), hjI⟩, hPrivate hx hjI hxj⟩)
    rw [card_erase_of_mem ha, hCard] at hSmall
    omega
  obtain ⟨p, hp, hpa⟩ := hAt
  have hSingleton : G.IsIndepSet (({p} : Finset (Fin 67)) : Set (Fin 67)) := by simp
  have hDisj : Disjoint R (I ∪ {p}) := by
    refine Finset.disjoint_left.mpr fun y hy h => ?_
    rcases mem_union.mp h with h | h
    · exact hROut hy h
    · exact hZero hy a ha ((mem_singleton.mp h).symm ▸ bare_symm hpa)
  have hBound : R.card ≤ 1 := near_saturated_unique_card_le_one
    (P := {p}) hSafe ha (by simp [hCard])
    (by simpa using hPOut hp) hI hSingleton
    (by simpa using (hPrivate hp ha hpa).2)
    (by simpa using bare_symm hpa)
    hDisj (by
      intro y hy
      obtain ⟨j, hj, hyj⟩ := hDom y (hROut hy)
      refine ⟨(hSole hy hj hyj) ▸ hyj.symm, ?_⟩
      intro k hk hyk
      exact ne_of_mem_erase hk (hSole hy (mem_of_mem_erase hk) hyk))
  omega

end Erdos151.TwelveAnchorPacking

open Finset SimpleGraph Erdos151.TwelveAnchorPacking

theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1.H1 := by
  classical
  intro G hG hNo14
  dsimp only
  intro I hI hCard hDom
  have contacts_eq (K : Finset (Fin 67)) (x : Fin 67)
      (d : DecidablePred (fun y => G.Adj x y ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w y)) :
      (@Finset.filter _ _ d K).card = bareContacts G K x := by
    apply congrArg Finset.card
    ext y
    simp only [Finset.mem_filter, Bare]
  have fiber_eq (P : Finset (Fin 67)) (a : Fin 67)
      (d : DecidablePred (fun x => G.Adj x a ∧ ¬ ∃ w, G.Adj w x ∧ G.Adj w a)) :
      @Finset.filter _ _ d P = P.filter (fun x => Bare G x a) := by
    ext y
    exact ⟨fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h),
      fun h => Finset.mem_filter.mpr (Finset.mem_filter.mp h)⟩
  simp only [contacts_eq, fiber_eq]
  intro hShort
  rcases (twelve_anchor_shortfall_forces_saturated_groups hG hNo14 hI hCard).2.2 hShort with
    ⟨hTwo, _⟩ | hThree
  · have hFloor := twelve_anchor_effective_ge_84_of_two_residual hG hNo14 hI hCard hDom hTwo
    omega
  · exact hThree
