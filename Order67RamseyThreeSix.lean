/-
Adapted from Mayank Kejriwal, Small Ramsey numbers in Lean (2026).
https://github.com/mayankkejriwal/small-ramsey-lean/blob/8b95565298eb8dc503310ae7ba4ee92bc1373f85/SmallRamsey/RamseyR36.lean
This port uses the existing R(3,4) and R(3,5) bounds and retains the upper-bound proof.

MIT License

Copyright (c) 2026 Mayank Kejriwal

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/
import Order67TenAnchorLinkCapsRamsey

/-! The upper bound R(3,6) ≤ 18. -/
open SimpleGraph Finset

namespace Erdos151.Order67

private abbrev RamseyTriangleIndependentOn (n t : Nat) : Prop :=
  ∀ J : SimpleGraph (Fin n), J.CliqueFree 3 → ¬ Jᶜ.CliqueFree t

namespace RamseyThreeSix
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A hypothetical counterexample: no triangle, and no 6 mutually
non-adjacent vertices. -/
structure Good (G : SimpleGraph V) : Prop where
  tri : ∀ {a b c : V}, G.Adj a b → G.Adj a c → ¬ G.Adj b c
  ind : ∀ S : Finset V, (∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) → S.card ≤ 5

omit [Fintype V] [DecidableRel G.Adj] in
lemma good_of_clique_free (h3 : G.CliqueFree 3) (h6 : Gᶜ.CliqueFree 6) : Good G := by
  constructor
  · intro a b c hab hac hbc
    exact h3 _ (is3Clique_iff.mpr ⟨a, b, c, hab, hac, hbc, rfl⟩)
  · intro S hS
    by_contra! hlt
    obtain ⟨T, hTS, hTc⟩ := exists_subset_card_eq (show 6 ≤ S.card by omega)
    refine h6 T ⟨?_, hTc⟩
    intro a ha b hb hab
    exact (G.compl_adj _ _).mpr ⟨hab, hS a (hTS ha) b (hTS hb)⟩

/- ### Tools for building sets of mutually non-adjacent vertices -/

omit [Fintype V] [DecidableRel G.Adj] in
lemma indep_insert {S : Finset V} {x : V} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (hx : ∀ a ∈ S, ¬ G.Adj x a) : ∀ a ∈ insert x S, ∀ b ∈ insert x S, ¬ G.Adj a b := by
  intro a ha b hb
  rw [mem_insert] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · rw [ha, hb]; exact G.irrefl
  · rw [ha]; exact hx b hb
  · rw [hb]; exact fun e => hx a ha e.symm
  · exact hS a ha b hb

omit [Fintype V] [DecidableRel G.Adj] in
lemma indep_union {S T : Finset V} (hS : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (hT : ∀ a ∈ T, ∀ b ∈ T, ¬ G.Adj a b) (hST : ∀ a ∈ S, ∀ b ∈ T, ¬ G.Adj a b) :
    ∀ a ∈ S ∪ T, ∀ b ∈ S ∪ T, ¬ G.Adj a b := by
  intro a ha b hb
  rw [mem_union] at ha hb
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · exact hS a ha b hb
  · exact hST a ha b hb
  · exact fun e => hST b hb a ha e.symm
  · exact hT a ha b hb

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
/-- In a triangle-free graph, a Ramsey bound `R(3,t) ≤ n` produces `t`
mutually non-adjacent vertices inside any set of `n` vertices. -/
lemma exists_indep (h : Good G) {t n : ℕ} (hR : RamseyTriangleIndependentOn n t) (S : Finset V)
    (hS : n ≤ S.card) :
    ∃ I ⊆ S, I.card = t ∧ ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b := by
  obtain ⟨W, hWS, hW⟩ := exists_subset_card_eq hS
  let e : Fin n ≃ W := (Fintype.equivFinOfCardEq (by simpa only [Fintype.card_coe] using hW)).symm
  let f : Fin n ↪ V := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hTriangle : (G.comap f).CliqueFree 3 := by
    intro T hT
    obtain ⟨a, b, c, hab, hac, hbc, _⟩ := is3Clique_iff.mp hT
    exact h.tri hab hac hbc
  have hLarge := hR (G.comap f) hTriangle
  unfold CliqueFree at hLarge
  push Not at hLarge
  obtain ⟨I, hI⟩ := hLarge
  refine ⟨I.map f, ?_, by simpa only [card_map] using hI.card_eq, ?_⟩
  · intro a ha
    obtain ⟨i, _, rfl⟩ := mem_map.mp ha
    exact hWS (e i).property
  · intro a ha b hb
    obtain ⟨i, hi, rfl⟩ := mem_map.mp ha
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hb
    by_cases heq : i = j
    · subst j
      exact G.irrefl
    · exact (((G.comap f).compl_adj _ _).mp (hI.isClique hi hj heq)).2

/- ### Step 1: every vertex has 4 or 5 neighbours -/

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma nb_indep (h : Good G) (v : V) [Fintype (G.neighborSet v)] :
    ∀ a ∈ G.neighborFinset v, ∀ b ∈ G.neighborFinset v, ¬ G.Adj a b :=
  fun _ ha _ hb => h.tri ((mem_neighborFinset _ _ _).1 ha) ((mem_neighborFinset _ _ _).1 hb)

omit [DecidableEq V] in
lemma deg_le (h : Good G) (v : V) : (G.neighborFinset v).card ≤ 5 :=
  h.ind _ (nb_indep h v)

/-- The non-neighbours of `v` (other than `v` itself). -/
def Q (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)

lemma mem_Q {v x : V} : x ∈ Q G v ↔ x ≠ v ∧ ¬ G.Adj v x := by simp [Q]

lemma card_Q (v : V) : (Q G v).card + (G.neighborFinset v).card + 1 = Fintype.card V := by
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x => x ≠ v ∧ ¬ G.Adj v x)
  have h2 : (univ.filter (fun x => ¬ (x ≠ v ∧ ¬ G.Adj v x))) = insert v (G.neighborFinset v) := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_neighborFinset]
    tauto
  have h3 : (insert v (G.neighborFinset v)).card = (G.neighborFinset v).card + 1 :=
    card_insert_of_notMem (by simp)
  rw [h2, h3, card_univ] at h1
  unfold Q
  omega

lemma four_le_deg (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    4 ≤ (G.neighborFinset v).card := by
  by_contra hlt
  have hQ : 14 ≤ (Q G v).card := by
    have := card_Q (G := G) v
    omega
  obtain ⟨I, hIQ, hIc, hI⟩ := exists_indep h ramseyThreeFiveOnFourteen (Q G v) hQ
  have hv : v ∉ I := fun hv => (mem_Q.1 (hIQ hv)).1 rfl
  have := h.ind (insert v I) (indep_insert hI (fun a ha => (mem_Q.1 (hIQ ha)).2))
  rw [card_insert_of_notMem hv, hIc] at this
  omega

/- ### Step 2: non-adjacent vertices have at least 8 neighbours between them -/

lemma eight_le_union (h : Good G) (hV : Fintype.card V = 18) {v w : V} (hvw : v ≠ w)
    (hadj : ¬ G.Adj v w) : 8 ≤ (G.neighborFinset v ∪ G.neighborFinset w).card := by
  by_contra hlt
  have h1 := card_filter_add_card_filter_not (s := (univ : Finset V))
    (fun x => x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x)
  have h2 : (univ.filter (fun x => ¬ (x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x))) ⊆
      insert v (insert w (G.neighborFinset v ∪ G.neighborFinset w)) := by
    intro x
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_union, mem_neighborFinset]
    tauto
  have h3 := card_le_card h2
  have h4 := card_insert_le v (insert w (G.neighborFinset v ∪ G.neighborFinset w))
  have h5 := card_insert_le w (G.neighborFinset v ∪ G.neighborFinset w)
  rw [card_univ, hV] at h1
  have hC : 9 ≤ (univ.filter (fun x => x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x)).card := by
    omega
  obtain ⟨I, hIC, hIc, hI⟩ := exists_indep h ramseyThreeFourOnNine _ hC
  have hm : ∀ x ∈ I, x ≠ v ∧ x ≠ w ∧ ¬ G.Adj v x ∧ ¬ G.Adj w x := fun x hx => by
    simpa using hIC hx
  have hw : w ∉ I := fun hw => (hm w hw).2.1 rfl
  have hv : v ∉ insert w I := by
    rw [mem_insert]
    rintro (e | e)
    · exact hvw e
    · exact (hm v e).1 rfl
  have := h.ind (insert v (insert w I))
    (indep_insert (indep_insert hI (fun a ha => (hm a ha).2.2.2)) (fun a ha => by
      rw [mem_insert] at ha
      rcases ha with ha | ha
      · rw [ha]; exact hadj
      · exact (hm a ha).2.2.1))
  rw [card_insert_of_notMem hv, card_insert_of_notMem hw, hIc] at this
  omega

/- ### Step 3: every vertex has exactly 5 neighbours -/

lemma deg_eq (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    (G.neighborFinset v).card = 5 := by
  have h4 := four_le_deg h hV v
  have h5 := deg_le h v
  by_contra hne
  obtain ⟨u, hu⟩ : (G.neighborFinset v).Nonempty := card_pos.1 (by omega)
  have huv : G.Adj v u := (mem_neighborFinset _ _ _).1 hu
  have hBc : 3 ≤ ((G.neighborFinset u).erase v).card := by
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 huv.symm)]
    have := four_le_deg h hV u
    omega
  -- a neighbour `b ≠ v` of `u` is adjacent to no other neighbour of `v`
  have key : ∀ a ∈ (G.neighborFinset v).erase u, ∀ b ∈ (G.neighborFinset u).erase v,
      ¬ G.Adj a b := by
    intro u' hu' b hb hadj
    rw [mem_erase, mem_neighborFinset] at hb hu'
    have hvb : ¬ G.Adj v b := fun e => h.tri huv.symm hb.2 e
    have h8 := eight_le_union h hV (Ne.symm hb.1) hvb
    have hui := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset b)
    have h5b := deg_le h b
    have h2 : 1 < (G.neighborFinset v ∩ G.neighborFinset b).card := by
      rw [one_lt_card]
      refine ⟨u, ?_, u', ?_, Ne.symm hu'.1⟩
      · rw [mem_inter, mem_neighborFinset, mem_neighborFinset]; exact ⟨huv, hb.2.symm⟩
      · rw [mem_inter, mem_neighborFinset, mem_neighborFinset]; exact ⟨hu'.2, hadj.symm⟩
    omega
  have hdisj : Disjoint ((G.neighborFinset v).erase u) ((G.neighborFinset u).erase v) := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    rw [mem_erase, mem_neighborFinset] at ha ha'
    exact h.tri huv ha.2 ha'.2
  have := h.ind ((G.neighborFinset v).erase u ∪ (G.neighborFinset u).erase v)
    (indep_union
      (fun a ha b hb => nb_indep h v a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      (fun a ha b hb => nb_indep h u a (mem_of_mem_erase ha) b (mem_of_mem_erase hb))
      key)
  rw [card_union_of_disjoint hdisj, card_erase_of_mem hu] at this
  omega

/-- Two distinct non-adjacent vertices have 1 or 2 common neighbours. -/
lemma codeg (h : Good G) (hV : Fintype.card V = 18) {v w : V} (hvw : v ≠ w)
    (hadj : ¬ G.Adj v w) :
    1 ≤ (G.neighborFinset v ∩ G.neighborFinset w).card ∧
      (G.neighborFinset v ∩ G.neighborFinset w).card ≤ 2 := by
  have h8 := eight_le_union h hV hvw hadj
  have hui := card_union_add_card_inter (G.neighborFinset v) (G.neighborFinset w)
  have hv := deg_eq h hV v
  have hw := deg_eq h hV w
  refine ⟨?_, by omega⟩
  by_contra h0
  have hempty : G.neighborFinset v ∩ G.neighborFinset w = ∅ := card_eq_zero.1 (by omega)
  have hwv : w ∉ G.neighborFinset v := by rw [mem_neighborFinset]; exact hadj
  have := h.ind (insert w (G.neighborFinset v)) (indep_insert (nb_indep h v) (fun a ha e => by
    have : a ∈ G.neighborFinset v ∩ G.neighborFinset w := by
      rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
      exact ⟨(mem_neighborFinset _ _ _).1 ha, e⟩
    rw [hempty] at this
    exact notMem_empty a this))
  rw [card_insert_of_notMem hwv, hv] at this
  omega


/- ### Step 4: private vertices -/

/-- The neighbours of `v` that are adjacent to `w`. -/
def R (G : SimpleGraph V) [DecidableRel G.Adj] (v w : V) : Finset V :=
  (G.neighborFinset v).filter (fun u => G.Adj u w)

omit [DecidableEq V] in
lemma mem_R {v w u : V} : u ∈ R G v w ↔ G.Adj v u ∧ G.Adj u w := by
  simp [R]

lemma R_eq_inter (v w : V) : R G v w = G.neighborFinset v ∩ G.neighborFinset w := by
  ext u
  rw [mem_R, mem_inter, mem_neighborFinset, mem_neighborFinset]
  exact ⟨fun hh => ⟨hh.1, hh.2.symm⟩, fun hh => ⟨hh.1, hh.2.symm⟩⟩

lemma card_R (h : Good G) (hV : Fintype.card V = 18) {v w : V} (hw : w ∈ Q G v) :
    1 ≤ (R G v w).card ∧ (R G v w).card ≤ 2 := by
  rw [R_eq_inter]
  exact codeg h hV (Ne.symm (mem_Q.1 hw).1) (mem_Q.1 hw).2

/-- **The counting lemma.** Let `T` be some of the neighbours of `v`, and let
`I` be mutually non-adjacent non-neighbours of `v` whose links to the
neighbours of `v` all go into `T`. Then `I` has at most as many elements as
`T`: otherwise `I` together with the neighbours of `v` outside `T` would be
6 mutually non-adjacent vertices. -/
lemma TL (h : Good G) (hV : Fintype.card V = 18) (v : V) (T : Finset V)
    (hT : T ⊆ G.neighborFinset v) (I : Finset V) (hI : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b)
    (hIv : ∀ x ∈ I, ¬ G.Adj v x) (hIR : ∀ x ∈ I, R G v x ⊆ T) : I.card ≤ T.card := by
  have hdisj : Disjoint (G.neighborFinset v \ T) I := by
    rw [Finset.disjoint_left]
    intro a ha ha'
    exact hIv a ha' ((mem_neighborFinset _ _ _).1 (mem_sdiff.1 ha).1)
  have := h.ind ((G.neighborFinset v \ T) ∪ I)
    (indep_union
      (fun a ha b hb => nb_indep h v a (mem_sdiff.1 ha).1 b (mem_sdiff.1 hb).1)
      hI
      (fun a ha x hx e => (mem_sdiff.1 ha).2
        (hIR x hx (mem_R.2 ⟨(mem_neighborFinset _ _ _).1 (mem_sdiff.1 ha).1, e⟩))))
  rw [card_union_of_disjoint hdisj] at this
  have h1 := card_sdiff_add_card_eq_card hT
  have h2 := deg_eq h hV v
  omega

/-- The non-neighbours of `v` that are adjacent to `u`. -/
def Bq (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : Finset V :=
  (Q G v).filter (fun b => G.Adj u b)

lemma mem_Bq {v u b : V} : b ∈ Bq G v u ↔ b ∈ Q G v ∧ G.Adj u b := by
  simp [Bq]

lemma card_Bq (h : Good G) (hV : Fintype.card V = 18) {v u : V} (hu : G.Adj v u) :
    (Bq G v u).card = 4 := by
  have h1 : Bq G v u = (G.neighborFinset u).erase v := by
    ext b
    rw [mem_Bq, mem_Q, mem_erase, mem_neighborFinset]
    exact ⟨fun hh => ⟨hh.1.1, hh.2⟩, fun hh => ⟨⟨hh.1, fun e => h.tri hu.symm hh.2 e⟩, hh.2⟩⟩
  rw [h1, card_erase_of_mem ((mem_neighborFinset _ _ _).2 hu.symm), deg_eq h hV u]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma Bq_indep_aux (h : Good G) {u a b : V} (ha : G.Adj u a) (hb : G.Adj u b) : ¬ G.Adj a b :=
  h.tri ha hb

/-- The *private* vertices of `u`: non-neighbours of `v` whose only link to
the neighbours of `v` is `u`. -/
def P (G : SimpleGraph V) [DecidableRel G.Adj] (v u : V) : Finset V :=
  (Bq G v u).filter (fun b => (R G v b).card = 1)

lemma mem_P {v u b : V} : b ∈ P G v u ↔ b ∈ Bq G v u ∧ (R G v b).card = 1 := by
  simp [P]

lemma R_of_P {v u b : V} (hu : G.Adj v u) (hb : b ∈ P G v u) : R G v b = {u} := by
  obtain ⟨hb1, hb2⟩ := mem_P.1 hb
  obtain ⟨x, hx⟩ := card_eq_one.1 hb2
  have : u ∈ R G v b := mem_R.2 ⟨hu, (mem_Bq.1 hb1).2⟩
  rw [hx, mem_singleton] at this
  rw [hx, this]

/-- Each neighbour of `v` has at most one private vertex. -/
lemma card_P_le (h : Good G) (hV : Fintype.card V = 18) {v u : V} (hu : G.Adj v u) :
    (P G v u).card ≤ 1 := by
  have := TL h hV v {u} (by
      intro x hx
      rw [mem_singleton] at hx
      rw [hx, mem_neighborFinset]; exact hu)
    (P G v u)
    (fun a ha b hb => h.tri (mem_Bq.1 (mem_P.1 ha).1).2 (mem_Bq.1 (mem_P.1 hb).1).2)
    (fun x hx => (mem_Q.1 (mem_Bq.1 (mem_P.1 hx).1).1).2)
    (fun x hx => by rw [R_of_P hu hx])
  simpa using this

/-- If `u` has a private vertex, then `u` shares at most one non-neighbour of
`v` with any other neighbour `u'` of `v`. -/
lemma card_common_le (h : Good G) (hV : Fintype.card V = 18) {v u u' a : V}
    (hu : G.Adj v u) (hu' : G.Adj v u') (hne : u ≠ u') (ha : a ∈ P G v u) :
    ((Bq G v u).filter (fun b => G.Adj u' b)).card ≤ 1 := by
  have haW : a ∉ (Bq G v u).filter (fun b => G.Adj u' b) := by
    intro hmem
    have : u' ∈ R G v a := mem_R.2 ⟨hu', (mem_filter.1 hmem).2⟩
    rw [R_of_P hu ha, mem_singleton] at this
    exact hne this.symm
  have hT : ({u, u'} : Finset V) ⊆ G.neighborFinset v := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rw [mem_neighborFinset]
    rcases hx with hx | hx <;> rw [hx] <;> assumption
  have := TL h hV v {u, u'} hT (insert a ((Bq G v u).filter (fun b => G.Adj u' b)))
    (by
      intro x hx y hy
      have hx' : G.Adj u x := by
        rw [mem_insert] at hx
        rcases hx with hx | hx
        · rw [hx]; exact (mem_Bq.1 (mem_P.1 ha).1).2
        · exact (mem_Bq.1 (mem_filter.1 hx).1).2
      have hy' : G.Adj u y := by
        rw [mem_insert] at hy
        rcases hy with hy | hy
        · rw [hy]; exact (mem_Bq.1 (mem_P.1 ha).1).2
        · exact (mem_Bq.1 (mem_filter.1 hy).1).2
      exact h.tri hx' hy')
    (by
      intro x hx
      rw [mem_insert] at hx
      rcases hx with hx | hx
      · rw [hx]; exact (mem_Q.1 (mem_Bq.1 (mem_P.1 ha).1).1).2
      · exact (mem_Q.1 (mem_Bq.1 (mem_filter.1 hx).1).1).2)
    (by
      intro x hx
      rw [mem_insert] at hx
      rcases hx with hx | hx
      · rw [hx, R_of_P hu ha]
        intro y hy
        rw [mem_singleton] at hy
        rw [hy]; exact mem_insert_self _ _
      · -- `x` is adjacent to both `u` and `u'`, and has at most two links
        have hxB := (mem_filter.1 hx).1
        have hsub : ({u, u'} : Finset V) ⊆ R G v x := by
          intro y hy
          rw [mem_insert, mem_singleton] at hy
          rcases hy with hy | hy
          · rw [hy]; exact mem_R.2 ⟨hu, (mem_Bq.1 hxB).2⟩
          · rw [hy]; exact mem_R.2 ⟨hu', (mem_filter.1 hx).2⟩
        have hc := (card_R h hV (mem_Bq.1 hxB).1).2
        have hpair : ({u, u'} : Finset V).card = 2 := card_pair_eq_two_iff.2 hne
        rw [← eq_of_subset_of_card_le hsub (by omega)])
  rw [card_insert_of_notMem haW, card_pair_eq_two_iff.2 hne] at this
  omega

/-- The neighbours of `v` that own a private vertex. -/
def N1 (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) : Finset V :=
  (G.neighborFinset v).filter (fun u => (P G v u).Nonempty)

lemma mem_N1 {v u : V} : u ∈ N1 G v ↔ G.Adj v u ∧ (P G v u).Nonempty := by
  simp [N1]

/-- At least four of the five neighbours of `v` own a private vertex.
(The 5 neighbours send 20 edges to the 12 non-neighbours, each of which
receives 1 or 2; so exactly 4 non-neighbours receive just one.) -/
lemma card_N1 (h : Good G) (hV : Fintype.card V = 18) (v : V) : 4 ≤ (N1 G v).card := by
  -- double counting of the edges between neighbours and non-neighbours of v
  have hsum : ∑ u ∈ G.neighborFinset v, (Bq G v u).card = ∑ w ∈ Q G v, (R G v w).card :=
    sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow G.Adj
  have hL : ∑ u ∈ G.neighborFinset v, (Bq G v u).card = 20 := by
    rw [sum_congr rfl (fun u hu => card_Bq h hV ((mem_neighborFinset _ _ _).1 hu)),
      sum_const, deg_eq h hV v]
    rfl
  have hQ : (Q G v).card = 12 := by
    have := card_Q (G := G) v
    have := deg_eq h hV v
    omega
  have hsplit := sum_filter_add_sum_filter_not (Q G v) (fun w => (R G v w).card = 1)
    (fun w => (R G v w).card)
  have hcards := card_filter_add_card_filter_not (s := Q G v) (fun w => (R G v w).card = 1)
  have h1 : ∑ w ∈ (Q G v).filter (fun w => (R G v w).card = 1), (R G v w).card
      = ((Q G v).filter (fun w => (R G v w).card = 1)).card := by
    rw [sum_congr rfl (fun w hw => (mem_filter.1 hw).2), sum_const, smul_eq_mul, mul_one]
  have h2 : ∑ w ∈ (Q G v).filter (fun w => ¬ (R G v w).card = 1), (R G v w).card
      = ((Q G v).filter (fun w => ¬ (R G v w).card = 1)).card * 2 := by
    rw [sum_congr rfl (fun w hw => (by
      have := card_R h hV (mem_filter.1 hw).1
      have := (mem_filter.1 hw).2
      omega : (R G v w).card = 2)), sum_const, smul_eq_mul]
  have hQ1 : ((Q G v).filter (fun w => (R G v w).card = 1)).card = 4 := by
    rw [h1, h2, ← hsum, hL] at hsplit
    omega
  -- every such non-neighbour is the private vertex of a member of N1
  have hsub : (Q G v).filter (fun w => (R G v w).card = 1) ⊆ (N1 G v).biUnion (P G v) := by
    intro w hw
    obtain ⟨hwQ, hwc⟩ := mem_filter.1 hw
    obtain ⟨u, hu⟩ := card_eq_one.1 hwc
    have huR : u ∈ R G v w := by rw [hu]; exact mem_singleton_self u
    obtain ⟨hvu, huw⟩ := mem_R.1 huR
    have hwP : w ∈ P G v u := mem_P.2 ⟨mem_Bq.2 ⟨hwQ, huw⟩, hwc⟩
    exact mem_biUnion.2 ⟨u, mem_N1.2 ⟨hvu, ⟨w, hwP⟩⟩, hwP⟩
  have hle := (card_le_card hsub).trans card_biUnion_le
  have hle2 : ∑ u ∈ N1 G v, (P G v u).card ≤ ∑ _u ∈ N1 G v, 1 :=
    sum_le_sum (fun u hu => card_P_le h hV (mem_N1.1 hu).1)
  rw [sum_const, smul_eq_mul, mul_one] at hle2
  omega

set_option linter.style.existsImplication false in
/-- A neighbour `u` of `v` owning a private vertex has a *non-partner*:
another neighbour `u'` of `v` sharing no non-neighbour of `v` with `u`. -/
lemma exists_nonpartner (h : Good G) (hV : Fintype.card V = 18) {v u : V}
    (hu : u ∈ N1 G v) :
    ∃ u' ∈ (G.neighborFinset v).erase u, ∀ b ∈ Q G v, G.Adj u b → ¬ G.Adj u' b := by
  obtain ⟨hvu, a, ha⟩ := mem_N1.1 hu
  by_contra hcon
  push Not at hcon
  -- choose, for each other neighbour u', a common vertex f u'
  have hex : ∀ u', ∃ b, u' ∈ (G.neighborFinset v).erase u →
      b ∈ Q G v ∧ G.Adj u b ∧ G.Adj u' b := by
    intro u'
    by_cases hm : u' ∈ (G.neighborFinset v).erase u
    · obtain ⟨b, hb⟩ := hcon u' hm
      exact ⟨b, fun _ => hb⟩
    · exact ⟨v, fun hm' => absurd hm' hm⟩
  choose f hf using hex
  have hcard : ((G.neighborFinset v).erase u).card ≤ ((Bq G v u).erase a).card := by
    apply card_le_card_of_injOn f
    · intro u' hu'
      have hu'm := mem_coe.1 hu'
      obtain ⟨hb1, hb2, hb3⟩ := hf u' hu'm
      rw [mem_coe, mem_erase]
      refine ⟨?_, mem_Bq.2 ⟨hb1, hb2⟩⟩
      intro e
      have : u' ∈ R G v a := by
        rw [← e]
        exact mem_R.2 ⟨(mem_neighborFinset _ _ _).1 (mem_of_mem_erase hu'm), hb3⟩
      rw [R_of_P hvu ha, mem_singleton] at this
      exact (mem_erase.1 hu'm).1 this
    · intro x hx y hy hxy
      have hxm := mem_coe.1 hx
      have hym := mem_coe.1 hy
      by_contra hne
      obtain ⟨hb1, hb2, hb3⟩ := hf x hxm
      obtain ⟨-, -, hc3⟩ := hf y hym
      rw [← hxy] at hc3
      have h3 : 2 < (R G v (f x)).card := by
        rw [two_lt_card_iff]
        refine ⟨u, x, y, mem_R.2 ⟨hvu, hb2⟩,
          mem_R.2 ⟨(mem_neighborFinset _ _ _).1 (mem_of_mem_erase hxm), hb3⟩,
          mem_R.2 ⟨(mem_neighborFinset _ _ _).1 (mem_of_mem_erase hym), hc3⟩,
          Ne.symm (mem_erase.1 hxm).1, Ne.symm (mem_erase.1 hym).1, hne⟩
      have := (card_R h hV hb1).2
      omega
  rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hvu), deg_eq h hV v,
    card_erase_of_mem (mem_P.1 ha).1, card_Bq h hV hvu] at hcard
  omega

/-- Two neighbours of `v`, each owning a private vertex, that share no
non-neighbour of `v`. -/
lemma exists_pair (h : Good G) (hV : Fintype.card V = 18) (v : V) :
    ∃ u1 u2, u1 ∈ N1 G v ∧ u2 ∈ N1 G v ∧ u1 ≠ u2 ∧
      ∀ b ∈ Q G v, G.Adj u1 b → ¬ G.Adj u2 b := by
  by_contra hcon
  push Not at hcon
  have hN1 := card_N1 h hV v
  obtain ⟨u, hu⟩ : (N1 G v).Nonempty := card_pos.1 (by omega)
  obtain ⟨u', hu', hnp⟩ := exists_nonpartner h hV hu
  have hu'N : G.Adj v u' := (mem_neighborFinset _ _ _).1 (mem_of_mem_erase hu')
  -- u' owns no private vertex, otherwise (u, u') is the pair we want
  have hu'1 : u' ∉ N1 G v := by
    intro hmem
    obtain ⟨b, hb, hb1, hb2⟩ := hcon u u' hu hmem (Ne.symm (mem_erase.1 hu').1)
    exact hnp b hb hb1 hb2
  -- so N1 is exactly the other four neighbours of v
  have hsubset : N1 G v ⊆ (G.neighborFinset v).erase u' := by
    intro x hx
    rw [mem_erase, mem_neighborFinset]
    exact ⟨fun e => hu'1 (e ▸ hx), (mem_N1.1 hx).1⟩
  have hc : ((G.neighborFinset v).erase u').card = 4 := by
    rw [card_erase_of_mem ((mem_neighborFinset _ _ _).2 hu'N), deg_eq h hV v]
  have heq : N1 G v = (G.neighborFinset v).erase u' :=
    eq_of_subset_of_card_le hsubset (by omega)
  -- every other neighbour x of v has u' as its non-partner
  have hall : ∀ x, G.Adj v x → x ≠ u' → ∀ b ∈ Q G v, G.Adj x b → ¬ G.Adj u' b := by
    intro x hx hxu'
    have hx1 : x ∈ N1 G v := by
      rw [heq, mem_erase, mem_neighborFinset]; exact ⟨hxu', hx⟩
    obtain ⟨y, hy, hynp⟩ := exists_nonpartner h hV hx1
    have hy1 : y ∉ N1 G v := by
      intro hmem
      obtain ⟨b, hb, hb1, hb2⟩ := hcon x y hx1 hmem (Ne.symm (mem_erase.1 hy).1)
      exact hynp b hb hb1 hb2
    have hyu' : y = u' := by
      by_contra hne
      apply hy1
      rw [heq, mem_erase]
      exact ⟨hne, mem_of_mem_erase hy⟩
    rw [hyu'] at hynp
    exact hynp
  -- hence all four vertices of Bq v u' are private to u': too many
  have hBP : Bq G v u' ⊆ P G v u' := by
    intro b hb
    obtain ⟨hbQ, hbu'⟩ := mem_Bq.1 hb
    refine mem_P.2 ⟨hb, ?_⟩
    have hsub : R G v b ⊆ {u'} := by
      intro x hx
      obtain ⟨hvx, hxb⟩ := mem_R.1 hx
      rw [mem_singleton]
      by_contra hne
      exact hall x hvx hne b hbQ hxb hbu'
    have h1 := card_le_card hsub
    rw [card_singleton] at h1
    have := (card_R h hV hbQ).1
    omega
  have := card_le_card hBP
  rw [card_Bq h hV hu'N] at this
  have := card_P_le h hV hu'N
  omega

/- ### Step 5: the contradiction -/

/-- Let `u1` own the private vertex `a`, and let `u2` be a non-partner of
`u1`. Then `a` is adjacent to every vertex `d` that is adjacent to none of
`v`, `u1`, `u2`. -/
lemma private_adj (h : Good G) (hV : Fintype.card V = 18) {v u1 u2 a d : V}
    (hu1 : G.Adj v u1) (hu2 : G.Adj v u2) (hne : u1 ≠ u2)
    (hnp : ∀ b ∈ Q G v, G.Adj u1 b → ¬ G.Adj u2 b) (ha : a ∈ P G v u1)
    (hd : d ∈ Q G v) (hd1 : ¬ G.Adj u1 d) (hd2 : ¬ G.Adj u2 d) : G.Adj a d := by
  by_contra hnad
  -- T = u1 together with the links of d
  have hu1T : u1 ∉ R G v d := fun hm => hd1 (mem_R.1 hm).2
  have hTsub : insert u1 (R G v d) ⊆ G.neighborFinset v := by
    intro x hx
    rw [mem_insert] at hx
    rw [mem_neighborFinset]
    rcases hx with hx | hx
    · rw [hx]; exact hu1
    · exact (mem_R.1 hx).1
  have hTc : (insert u1 (R G v d)).card = (R G v d).card + 1 := card_insert_of_notMem hu1T
  -- the neighbours of u1 all of whose links lie in T
  have hdgood : d ∉ (Bq G v u1).filter (fun b => R G v b ⊆ insert u1 (R G v d)) :=
    fun hm => hd1 (mem_Bq.1 (mem_filter.1 hm).1).2
  have hTL := TL h hV v (insert u1 (R G v d)) hTsub
    (insert d ((Bq G v u1).filter (fun b => R G v b ⊆ insert u1 (R G v d))))
    (indep_insert
      (fun x hx y hy => h.tri (mem_Bq.1 (mem_filter.1 hx).1).2 (mem_Bq.1 (mem_filter.1 hy).1).2)
      (by
        intro b hb hdb
        obtain ⟨hbB, hbT⟩ := mem_filter.1 hb
        obtain ⟨hbQ, hu1b⟩ := mem_Bq.1 hbB
        by_cases hc1 : (R G v b).card = 1
        · -- b is private to u1, so b = a
          have hbP : b ∈ P G v u1 := mem_P.2 ⟨hbB, hc1⟩
          have hba : b = a := card_le_one.1 (card_P_le h hV hu1) b hbP a ha
          rw [hba] at hdb
          exact hnad hdb.symm
        · -- b has a second link x, which is also a link of d
          have hc2 : 1 < (R G v b).card := by
            have := (card_R h hV hbQ).1
            omega
          obtain ⟨x, hx, hxne⟩ := exists_mem_ne hc2 u1
          have hxT := hbT hx
          rw [mem_insert] at hxT
          rcases hxT with hxT | hxT
          · exact hxne hxT
          · exact h.tri (mem_R.1 hxT).2 (mem_R.1 hx).2 hdb))
    (by
      intro x hx
      rw [mem_insert] at hx
      rcases hx with hx | hx
      · rw [hx]; exact (mem_Q.1 hd).2
      · exact (mem_Q.1 (mem_Bq.1 (mem_filter.1 hx).1).1).2)
    (by
      intro x hx
      rw [mem_insert] at hx
      rcases hx with hx | hx
      · rw [hx]; exact subset_insert _ _
      · exact (mem_filter.1 hx).2)
  rw [card_insert_of_notMem hdgood, hTc] at hTL
  -- the remaining neighbours of u1 are few
  have hsplit := card_filter_add_card_filter_not (s := Bq G v u1)
    (fun b => R G v b ⊆ insert u1 (R G v d))
  rw [card_Bq h hV hu1] at hsplit
  have hbad : (Bq G v u1).filter (fun b => ¬ R G v b ⊆ insert u1 (R G v d)) ⊆
      ((G.neighborFinset v \ insert u1 (R G v d)).erase u2).biUnion
        (fun x => (Bq G v u1).filter (fun b => G.Adj x b)) := by
    intro b hb
    obtain ⟨hbB, hbT⟩ := mem_filter.1 hb
    obtain ⟨x, hx, hxT⟩ := not_subset.1 hbT
    obtain ⟨hvx, hxb⟩ := mem_R.1 hx
    refine mem_biUnion.2 ⟨x, ?_, mem_filter.2 ⟨hbB, hxb⟩⟩
    rw [mem_erase, mem_sdiff, mem_neighborFinset]
    refine ⟨?_, hvx, hxT⟩
    intro e
    rw [e] at hxb
    exact hnp b (mem_Bq.1 hbB).1 (mem_Bq.1 hbB).2 hxb
  have hbadc := (card_le_card hbad).trans card_biUnion_le
  have hbadc2 : ∑ x ∈ (G.neighborFinset v \ insert u1 (R G v d)).erase u2,
      ((Bq G v u1).filter (fun b => G.Adj x b)).card ≤
      ∑ _x ∈ (G.neighborFinset v \ insert u1 (R G v d)).erase u2, 1 := by
    apply sum_le_sum
    intro x hx
    obtain ⟨-, hx2⟩ := mem_erase.1 hx
    obtain ⟨hxN, hxT⟩ := mem_sdiff.1 hx2
    exact card_common_le h hV hu1 ((mem_neighborFinset _ _ _).1 hxN)
      (fun e => hxT (e ▸ mem_insert_self _ _)) ha
  rw [sum_const, smul_eq_mul, mul_one] at hbadc2
  have hu2mem : u2 ∈ G.neighborFinset v \ insert u1 (R G v d) := by
    rw [mem_sdiff, mem_neighborFinset, mem_insert]
    refine ⟨hu2, ?_⟩
    rintro (e | e)
    · exact hne e.symm
    · exact hd2 (mem_R.1 e).2
  have h3 := card_erase_of_mem hu2mem
  have h4 := card_sdiff_add_card_eq_card hTsub
  have h5 := deg_eq h hV v
  have h6 := card_pos.2 ⟨u2, hu2mem⟩
  omega

/-- **There is no counterexample on 18 vertices.** -/
theorem no_good (h : Good G) (hV : Fintype.card V = 18) : False := by
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨u1, u2, h1, h2, hne, hnp⟩ := exists_pair h hV v
  obtain ⟨hu1, a1, ha1⟩ := mem_N1.1 h1
  obtain ⟨hu2, a2, ha2⟩ := mem_N1.1 h2
  have hnp' : ∀ b ∈ Q G v, G.Adj u2 b → ¬ G.Adj u1 b := fun b hb h2b h1b => hnp b hb h1b h2b
  -- D = the vertices adjacent to none of v, u1, u2; there are at least 4
  have hDc : 4 ≤ ((Q G v).filter (fun d => ¬ (G.Adj u1 d ∨ G.Adj u2 d))).card := by
    have hs := card_filter_add_card_filter_not (s := Q G v) (fun d => G.Adj u1 d ∨ G.Adj u2 d)
    have hor : (Q G v).filter (fun d => G.Adj u1 d ∨ G.Adj u2 d) = Bq G v u1 ∪ Bq G v u2 :=
      filter_or _ _ _
    have hu := card_union_le (Bq G v u1) (Bq G v u2)
    rw [card_Bq h hV hu1, card_Bq h hV hu2] at hu
    rw [hor] at hs
    have hQ := card_Q (G := G) v
    have := deg_eq h hV v
    omega
  -- a1 and a2 are both adjacent to everything in D
  have hadj : ∀ d ∈ (Q G v).filter (fun d => ¬ (G.Adj u1 d ∨ G.Adj u2 d)),
      G.Adj a1 d ∧ G.Adj a2 d := by
    intro d hd
    obtain ⟨hdQ, hdn⟩ := mem_filter.1 hd
    have hd1 : ¬ G.Adj u1 d := fun e => hdn (Or.inl e)
    have hd2 : ¬ G.Adj u2 d := fun e => hdn (Or.inr e)
    exact ⟨private_adj h hV hu1 hu2 hne hnp ha1 hdQ hd1 hd2,
      private_adj h hV hu2 hu1 (Ne.symm hne) hnp' ha2 hdQ hd2 hd1⟩
  obtain ⟨d0, hd0⟩ : ((Q G v).filter (fun d => ¬ (G.Adj u1 d ∨ G.Adj u2 d))).Nonempty :=
    card_pos.1 (by omega)
  -- a1 ≠ a2 and they are not adjacent
  have ha1B := mem_Bq.1 (mem_P.1 ha1).1
  have ha2B := mem_Bq.1 (mem_P.1 ha2).1
  have hne12 : a1 ≠ a2 := by
    intro e
    rw [e] at ha1B
    exact hnp a2 ha1B.1 ha1B.2 ha2B.2
  have hnadj : ¬ G.Adj a1 a2 :=
    h.tri (hadj d0 hd0).1.symm (hadj d0 hd0).2.symm
  -- but they have at least 4 common neighbours
  have hsub : (Q G v).filter (fun d => ¬ (G.Adj u1 d ∨ G.Adj u2 d)) ⊆
      G.neighborFinset a1 ∩ G.neighborFinset a2 := by
    intro d hd
    rw [mem_inter, mem_neighborFinset, mem_neighborFinset]
    exact hadj d hd
  have := card_le_card hsub
  have := (codeg h hV hne12 hnadj).2
  omega

end RamseyThreeSix

theorem ramseyThreeSixOnEighteen (G : SimpleGraph (Fin 18))
    (hTri : G.CliqueFree 3) : ¬ Gᶜ.CliqueFree 6 := by
  classical
  intro hSix
  exact RamseyThreeSix.no_good (RamseyThreeSix.good_of_clique_free hTri hSix) (by simp)

end Erdos151.Order67
