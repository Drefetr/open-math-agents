import StarGraph

/-! Pay the three sites on the graph *after* erasing the star.
Every independent old selection is tested directly. -/

namespace Price58.StarChoice
open Finset

variable {V U : Type} [DecidableEq V] [DecidableEq U] {h C : ℕ}
    {D : Design V h} {P : Grouped D U C} (w : StarChoice P)

private theorem endpoints {t : Finset U} (free : w.erased.Free t) (new : ¬ P.H.Free t) :
    w.c ∈ t ∧ ∃ y ∈ t, y ∈ w.leaves := by
  by_contra bad
  apply new
  intro i hi j hj e
  apply free i hi j hj
  exact ⟨e,fun a => bad ⟨a.1 ▸ hi,j,hj,a.2⟩,fun a => bad ⟨a.1 ▸ hj,i,hi,a.2⟩⟩

private theorem retains {t : Finset U} (free : w.erased.Free t)
    {x y : U} (hx : x ∈ t \ w.points) (hy : y ∈ t) : ¬ P.H.adj x y := by
  obtain ⟨xt,xo⟩ := mem_sdiff.mp hx
  intro e
  exact free _ xt _ hy ⟨e,fun a => xo (mem_insert.mpr (.inl a.1)),
    fun a => xo (mem_insert.mpr (.inr a.2))⟩

variable [Fintype V]

/-- Both ends of an erased edge were chosen. After setting aside the star,
the occupied indices admit the extra index zero. -/
theorem damaged (o : Outer P) (rank : Ranked D) {t : Finset U}
    (free : w.erased.Free t) (new : ¬ P.H.Free t) : t.card + 2 ≤ C := by
  obtain ⟨ct,y,yt,yL⟩ := w.endpoints free new
  obtain ⟨i,hi,rfl⟩ := mem_image.mp yL
  let b := t \ w.points
  have fb : P.H.Free b := fun _ hx _ hy => w.retains free hx (mem_sdiff.mp hy).1
  have nz : D.zero ∉ P.indices b := by
    intro h0
    obtain ⟨x,hx,hx'⟩ := P.mem_indices.mp h0
    exact w.retains free hx yt (P.cls_edges D.zero i (D.origin.symm ▸ hi) x hx' _ (w.hl i hi))
  have ds : ∀ j ∈ P.indices b, D.zero ∉ D.N j := by
    intro j hj nj
    obtain ⟨x,hx,hx'⟩ := P.mem_indices.mp hj
    exact w.retains free hx ct (P.cls_edges _ _ nj x hx' _ w.hc)
  have strict : (P.indices b).card + 1 ≤ D.S.card := by
    have small := (rank _ (P.indices_free fb)).1
    by_contra bad
    obtain ⟨j,hj,nj⟩ := Design.maximal_support rank (by omega : (P.indices b).card = D.S.card)
      (P.indices_free fb) nz
    exact ds j hj nj
  have mul := Nat.mul_le_mul_right P.m strict
  rw [Nat.add_mul, Nat.one_mul, ← P.capacity] at mul
  have size := o.coarse b
  have bound : t.card ≤ b.card + w.points.card := by
    have hsub : t ⊆ b ∪ w.points := by
      intro x hx
      by_cases h : x ∈ w.points
      · exact mem_union_right _ h
      exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩)
    exact (card_le_card hsub).trans (card_union_le ..)
  have star : w.points.card ≤ D.S.card + 1 :=
    (card_insert_le ..).trans (Nat.add_le_add_right card_image_le _)
  have := o.slack
  omega

def pick (j : V) (i : Fin 3) : U :=
  if i = 2 then w.l j else if i = 0 then w.p j else w.q j

omit [Fintype V] in
theorem distinct {j : V} (hj : j ∈ D.S) : Function.Injective (w.pick j) := by
  intro a b
  have pq := w.pq j hj
  have pl := w.pl j hj
  have ql := w.ql j hj
  have cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases cases a with rfl|rfl|rfl <;> rcases cases b with rfl|rfl|rfl <;>
    simp [pick, pq, pl, ql, Ne.symm pq, Ne.symm pl, Ne.symm ql]

omit [Fintype V] in
theorem picked {j : V} (hj : j ∈ D.S) (i : Fin 3) :
    w.pick j i ∈ P.cls j ∧ w.pick j i ∈ w.rows i := by
  unfold pick rows
  split
  · exact ⟨w.hl j hj, mem_insert_of_mem (mem_image_of_mem _ hj)⟩
  split
  · exact ⟨w.hp j hj, mem_image_of_mem _ hj⟩
  · exact ⟨w.hq j hj, mem_image_of_mem _ hj⟩

/-- If an old selection was already independent then charge each site to
an omitted point on an A support. A B support pays for one site directly. -/
theorem undamaged (tr : P.TraceBound) {s : Finset (Fin 3)} {t : Finset U}
    (hs : triple.Free s) (ht : P.H.Free t)
    (off : ∀ i ∈ s, Disjoint (w.rows i) t) : s.card + t.card ≤ C := by
  have bound := triple_size hs
  by_cases large : C ≤ t.card + 2
  · rcases tr t ht large with ⟨a,sz⟩ | ⟨b,sz⟩
    · obtain ⟨i,hi,hj⟩ := D.hit _ a
      have hj' := D.homes i hi
      have le : s.card ≤ ((P.indices t).biUnion P.cls \ t).card := by
        apply card_le_card_of_injOn (w.pick (D.home i)) _ (w.distinct hj').injOn
        intro l hl
        obtain ⟨cls,row⟩ := w.picked hj' l
        exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,hj,cls⟩,disjoint_left.mp (off l hl) row⟩
      omega
    · by_cases has : 2 ∈ s
      · have miss : w.c ∉ t := disjoint_left.mp (off 2 has)
          (show w.c ∈ w.rows 2 by simp [rows, points])
        have pos : 0 < ((P.indices t).biUnion P.cls \ t).card :=
          card_pos.mpr ⟨_,mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,D.b_zero _ b,w.hc⟩,miss⟩⟩
        omega
      have small := other_sites hs
      rw [erase_eq_of_notMem has] at small
      omega
  · omega

theorem extend (o : Outer P) (rank : Ranked D) (tri : P.H.TriangleFree) :
    w.erased.Extension C triple w.rows := by
  refine ⟨fun e f g => tri e.1 f.1 g.1, triple_tri, w.row_free, w.apart, ?_⟩
  intro s t hs ht off
  by_cases old : P.H.Free t
  · exact w.undamaged (o.traces rank) hs old off
  · have := w.damaged o rank ht old
    have := triple_size hs
    omega

end Price58.StarChoice
