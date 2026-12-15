import Order67G11AnchorEquality

/-! The seven bare neighbours in the uncovered set are all the contacts
of each of the six remaining vertices. Every two have a common bare
neighbour, which cannot be a bare neighbour of any third vertex in I. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {I L U : Finset (Fin 67)}

private theorem anchor_independent {a : Fin 67} (S : Finset (Fin 67))
    (adj : ∀ y ∈ S, G.Adj a y) (bare : ∀ y z, y ∈ S → z ∈ S → y ≠ z →
      Bare G a y ∨ Bare G a z) : G.IsIndepSet S := by
  intro y hy z hz ne yz
  rcases bare y z hy hz ne with h|h
  · exact h.2 ⟨z,(adj z hz).symm,yz.symm⟩
  · exact h.2 ⟨y,(adj y hy).symm,yz⟩

theorem SixAnchor.cross (s : SixAnchor G I L U) (cap : ∀ S, Safe G S → S.card ≤ 13)
    {a x} (ha : a ∈ I \ L) (hx : x ∈ U) (ax : G.Adj a x) : Bare G a x := by
  by_contra no
  let X := U.filter (Bare G a)
  have out : x ∉ X := fun h => no (mem_filter.mp h).2
  have sub : insert x X ⊆ U := insert_subset hx (filter_subset _ _)
  have sl : G.IsIndepSet L := fun _ h _ k => s.ind (s.sub h) (s.sub k)
  have sy : G.IsIndepSet (insert x X : Finset _) := by
    apply anchor_independent (a := a)
    · intro y hy
      rcases mem_insert.mp hy with rfl|h
      · exact ax
      · exact (mem_filter.mp h).2.1
    · intro y z hy hz ne
      rcases mem_insert.mp hy with rfl|h
      · exact .inr (mem_filter.mp ((mem_insert.mp hz).resolve_left ne.symm)).2
      · exact .inl (mem_filter.mp h).2
  have ub := cap _ (safe_union_of_independent sl sy
    (fun i hi z hz => s.miss i hi z (sub hz)))
  rw [card_union_of_disjoint ((s.dis.mono_left s.sub).mono_right sub),
    card_insert_of_notMem out,s.lc,show X.card = 7 from s.seven a ha] at ub
  omega

theorem SixAnchor.double (s : SixAnchor G I L U) (cap : ∀ S, Safe G S → S.card ≤ 13)
    {a b} (ha : a ∈ I \ L) (hb : b ∈ I \ L) (ne : a ≠ b) :
    ∃ x ∈ U, Bare G a x ∧ Bare G b x := by
  by_contra no
  let X := U.filter (Bare G a)
  have rest : insert b L ⊆ I.erase a := by
    apply insert_subset (mem_erase.mpr ⟨ne.symm,(mem_sdiff.mp hb).1⟩)
    intro i hi
    exact mem_erase.mpr ⟨fun e => (mem_sdiff.mp ha).2 (e ▸ hi),s.sub hi⟩
  have sub : insert b L ⊆ I := rest.trans (erase_subset _ _)
  have sl : G.IsIndepSet (insert b L : Finset _) := fun _ h _ k => s.ind (sub h) (sub k)
  have sx : G.IsIndepSet X := anchor_independent (a := a) X
    (fun _ h => (mem_filter.mp h).2.1) (fun _ _ h _ _ => .inl (mem_filter.mp h).2)
  have miss (i) (hi : i ∈ insert b L) (x) (hx : x ∈ X) : ¬ Bare G i x := by
    obtain ⟨xu,ax⟩ := mem_filter.mp hx
    rcases mem_insert.mp hi with rfl|il
    · exact fun bx => no ⟨x,xu,ax,bx⟩
    · exact s.miss i il x xu
  have ub := cap _ (safe_union_of_independent sl sx miss)
  rw [card_union_of_disjoint ((s.dis.mono_left sub).mono_right (show X ⊆ U from filter_subset _ _)),
    card_insert_of_notMem (mem_sdiff.mp hb).2,s.lc,show X.card = 7 from s.seven a ha] at ub
  omega

theorem SixAnchor.pair_only (s : SixAnchor G I L U)
    {a b x} (ha : a ∈ I \ L) (hb : b ∈ I \ L) (ne : a ≠ b) (hx : x ∈ U)
    (ax : Bare G a x) (bx : Bare G b x) {c} (hc : c ∈ I) (cx : Bare G c x) :
    c = a ∨ c = b := by
  by_contra! other
  have out : c ∉ L := fun cl => s.miss c cl x hx cx
  let T := (I \ L).filter fun i => Bare G i x
  have sub : ({a,b,c} : Finset _) ⊆ T := by
    refine insert_subset (mem_filter.mpr ⟨ha,ax⟩) (insert_subset (mem_filter.mpr ⟨hb,bx⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hc,out⟩,cx⟩)))
  have le := (card_le_card sub).trans (s.twice x hx)
  simp [ne,Ne.symm other.1,Ne.symm other.2] at le

#print axioms SixAnchor.cross
#print axioms SixAnchor.double
#print axioms SixAnchor.pair_only
end Erdos151.Order67.G11
