import GroupDamage

namespace Price58

open Finset

variable {V : Type} [DecidableEq V] {h : ℕ}

/-- One terminal side.  All contacts, counts and guards here are *before* edits.
The separate response hypothesis of Grouped is the private-layer conclusion
of Transfer §1.  It permits arbitrary changes among nonlink core pairs. -/
structure Raw (D : Design V h) (U : Type) [DecidableEq U] (C : ℕ) where
  H : Graph U
  cls : V → Finset U
  layer : V → Finset U
  M : Finset U
  W : Finset U
  tag : U → V
  k : ℕ
  m : ℕ
  link : U → U → Prop
  capacity : C = D.S.card * m
  cls_tag : ∀ j, ∀ x ∈ cls j, tag x = j
  layer_tag : ∀ i ∈ D.S, ∀ x ∈ layer i, tag x = D.home i
  layer_apart : ∀ i ∈ D.S, ∀ j ∈ D.S, i ≠ j → Disjoint (layer i) (layer j)
  cls_apart : ∀ j, ∀ i ∈ D.S, Disjoint (cls j) (M ∪ layer i)
  cls_W : ∀ j, Disjoint (cls j) W
  cls_size : ∀ j, j ≠ D.zero → (cls j).card + (D.S.filter (fun i => D.home i = j)).card * k = m
  zero_size : (cls D.zero).card + W.card + 1 = m
  cls_edges : ∀ i, ∀ j ∈ D.N i, ∀ x ∈ cls i, ∀ y ∈ cls j, H.adj x y
  sees_W : ∀ i ∈ D.S, ∀ x ∈ cls i, ∀ y ∈ W, H.adj x y
  prescribed : ∀ j, ∀ u ∈ cls j, ∀ i ∈ D.S, D.home i ∈ D.N j →
    ∃ R : Finset U, R ⊆ layer i ∧ R.card = k ∧ ∀ x ∈ R, H.adj u x
  a_free : ∀ t, D.A t → H.Free (t.biUnion cls)
  a_cross : ∀ t, D.A t → ∀ i ∈ D.S, D.home i ∈ t →
    ∀ x ∈ t.biUnion cls, ∀ y ∈ M ∪ layer i, ¬ H.adj x y
  b_free : ∀ t, D.B t → H.Free (t.biUnion cls ∪ W)
  guards : ∀ x ∈ cls D.zero ∪ W, ∀ y ∈ cls D.zero ∪ W, x ≠ y → H.Protected h x y

/-- Add the two link consequences of the senders, and the selector response. -/
structure Grouped (D : Design V h) (U : Type) [DecidableEq U] (C : ℕ)
    extends Raw D U C where
  opposite : ∀ x y, link x y → ¬ H.adj x y → H.Protected h x y
  witness : ∀ i ∈ D.S, ∀ x y, link x y → H.adj x y →
    ∃ centres : Finset U, h ≤ centres.card ∧ ∀ z ∈ centres,
      z ≠ x ∧ z ≠ y ∧ ¬ H.adj x z ∧ ¬ H.adj y z ∧
      ∃ B : Finset U, B ⊆ layer i ∧ ({x,y,z} : Finset U) ⊆ M ∧
        (B ∪ {x,y,z}).card = k + 1 ∧
        ∀ u ∈ B, ∀ v ∈ B ∪ {x,y,z}, ¬ H.adj u v
  response : ∀ i ∈ D.S, ∀ K : Graph U, K.TriangleFree →
    (∀ x ∈ layer i, ∀ y ∈ M ∪ layer i, H.adj x y ↔ K.adj x y) →
    (∀ x y, link x y → (H.adj x y ↔ K.adj x y)) →
    ∀ R : Finset U, R ⊆ M ∪ layer i → K.Free R →
      ∃ B : Finset U, B ⊆ M ∪ layer i ∧ B.card = k ∧ K.Free B ∧ Disjoint R B

namespace Grouped

variable {D : Design V h} {U : Type} [DecidableEq U] {C : ℕ}
variable (P : Grouped D U C)

/-- All layers must be counted separately when a home is repeated. -/
def active (D : Design V h) (t : Finset V) : Finset V := D.S.filter (fun i => D.home i ∈ t)

theorem cls_disjoint {i j : V} (ne : i ≠ j) : Disjoint (P.cls i) (P.cls j) := by
  intro s a b x hx
  exact False.elim (ne ((P.cls_tag i x (a hx)).symm.trans (P.cls_tag j x (b hx))))

theorem blocks_card (t : Finset V) :
    (t.biUnion P.cls).card = ∑ i ∈ t, (P.cls i).card :=
  card_biUnion (fun _ _ _ _ ne => P.cls_disjoint ne)

private theorem times_sum (f : V → ℕ) (k : ℕ) (t : Finset V) :
    (∑ j ∈ t, f j) * k = ∑ j ∈ t, f j * k := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert x t ht ih => rw [sum_insert ht, sum_insert ht, Nat.add_mul, ih]

theorem a_size {t : Finset V} (a : D.A t) :
    (t.biUnion P.cls).card + (active D t).card * P.k = C := by
  rw [P.blocks_card, active, ← sum_card_fiberwise_eq_card_filter,
    times_sum, ← sum_add_distrib]
  refine Eq.trans ?_ P.capacity.symm
  rw [← D.a_card t a]
  exact sum_const_nat (fun j hj => P.cls_size j (fun eq => D.a_zero t a (eq ▸ hj)))

theorem b_size {t : Finset V} (b : D.B t) :
    (t.biUnion P.cls ∪ P.W).card + 1 = C := by
  have z := D.b_zero t b
  have rest : ∀ j ∈ t.erase D.zero, (P.cls j).card = P.m := by
    intro j hj
    obtain ⟨ne,mem⟩ := mem_erase.mp hj
    have a := P.cls_size j ne
    have empty : (D.S.filter (fun i => D.home i = j)) = ∅ := by
      refine filter_eq_empty_iff.mpr ?_
      intro i hi eq
      exact disjoint_left.mp (D.b_disj t b) mem (eq ▸ D.homes i hi)
    simpa [empty] using a
  have dis : Disjoint (t.biUnion P.cls) P.W := by
    refine disjoint_left.mpr ?_
    intro u hu
    obtain ⟨i,_,p⟩ := mem_biUnion.mp hu
    exact disjoint_left.mp (P.cls_W i) p
  rw [card_union_of_disjoint dis, P.blocks_card, ← add_sum_erase _ _ z,
    sum_const_nat rest]
  refine Eq.trans ?_ P.capacity.symm
  rw [← D.b_card t b]
  have sz : (t.erase D.zero).card + 1 = t.card := card_erase_add_one z
  have szm := congrArg (fun a => a * P.m) sz
  simp only [Nat.add_mul, Nat.one_mul] at szm
  have := P.zero_size
  omega

theorem layer_classes (i : V) (hi : i ∈ D.S) (t : Finset V) :
    Disjoint (t.biUnion P.cls) (P.M ∪ P.layer i) := by
  refine disjoint_left.mpr ?_
  intro x hx
  obtain ⟨j,_,p⟩ := mem_biUnion.mp hx
  exact disjoint_left.mp (P.cls_apart j i hi) p

/-- Each point in each outside class is adjacent to a set of C old points.
For triangle-free final graphs we can test a row containing the point
by looking at these neighbours alone. -/
theorem outside_neighbours {j : V} (hj : j ∉ D.S) {u : U} (hu : u ∈ P.cls j) :
    ∃ t : Finset U, t.card = C ∧ ∀ x ∈ t, P.H.adj u x := by
  classical
  let A := active D (D.N j)
  have act (i : V) (hi : i ∈ A) : i ∈ D.S ∧ D.home i ∈ D.N j := mem_filter.mp hi
  have chooseParts (i : V) : ∃ R : Finset U, i ∈ A →
      R ⊆ P.layer i ∧ R.card = P.k ∧ ∀ x ∈ R, P.H.adj u x := by
    by_cases hi : i ∈ A
    · obtain ⟨R,p⟩ := P.prescribed j u hu i (act i hi).1 (act i hi).2
      exact ⟨R,fun _ => p⟩
    · exact ⟨∅,fun a => False.elim (hi a)⟩
  choose R parts using chooseParts
  have sep : (A : Set V).PairwiseDisjoint R := by
    intro i hi l hl il
    exact Disjoint.mono (parts i hi).1 (parts l hl).1
      (P.layer_apart i (act i hi).1 l (act l hl).1 il)
  have dis : Disjoint ((D.N j).biUnion P.cls) (A.biUnion R) := by
    refine disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp hy
    exact disjoint_left.mp (P.layer_classes i (act i hi).1 _) hx
      (mem_union_right _ ((parts i hi).1 hx'))
  refine ⟨(D.N j).biUnion P.cls ∪ A.biUnion R, ?_, ?_⟩
  · rw [card_union_of_disjoint dis, card_biUnion sep, sum_const_nat (fun i hi => (parts i hi).2.1)]
    exact P.a_size (D.star j hj)
  · intro x hx
    rcases mem_union.mp hx with m|m
    · obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp m
      exact P.cls_edges j i hi u hu x hx'
    · obtain ⟨i,hi,hx'⟩ := mem_biUnion.mp m
      exact (parts i hi).2.2 x hx'

end Grouped

end Price58
