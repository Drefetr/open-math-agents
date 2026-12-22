import Order67G11AnchorEquality
import Order67G11AnchorRoot

/-! At equality, a vertex with no bare contact into the independent set
cannot touch any of the six remaining anchors. A triangle at a retained
marked neighbour would violate this condition. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {v : Fin 67}

theorem SixAnchor.no_contact {I L U : Finset (Fin 67)} (data : SixAnchor G I L U)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13) {i z : Fin 67}
    (hi : i ∈ I \ L) (out : z ∉ I) (miss : ∀ a ∈ I, ¬ Bare G a z) : ¬ G.Adj i z := by
  intro edge
  let P := (anchorSingle G I L U).filter (Bare G i)
  have ic := (mem_sdiff.mp hi).1
  have nz : z ∉ P := fun hz => miss i ic (mem_filter.mp hz).2
  have no (a) (ha : a ∈ I.erase i) (x) (hx : x ∈ P) : ¬ Bare G a x := by
    obtain ⟨single,ix⟩ := mem_filter.mp hx
    obtain ⟨xu,one⟩ := mem_filter.mp single
    by_cases al : a ∈ L
    · exact data.miss a al x xu
    intro ax
    obtain ⟨b,hb⟩ := card_eq_one.mp
      (show ((I \ L).filter fun j => Bare G j x).card = 1 from one)
    have mem (j) (hj : j ∈ I \ L) (jx : Bare G j x) : j = b :=
      mem_singleton.mp (hb ▸ (mem_filter.mpr ⟨hj,jx⟩ : j ∈ (I \ L).filter fun k => Bare G k x))
    exact (mem_erase.mp ha).1 ((mem a (mem_sdiff.mpr ⟨mem_of_mem_erase ha,al⟩) ax).trans
      (mem i hi ix).symm)
  have ind : G.IsIndepSet (insert z P : Finset (Fin 67)) := by
    have near (x) (hx : x ∈ insert z P) : G.Adj i x := by
      rcases mem_insert.mp hx with rfl|h
      · exact edge
      · exact (mem_filter.mp h).2.1
    intro x hx y hy ne e
    rcases mem_insert.mp hx with rfl|h
    · rcases mem_insert.mp hy with rfl|h'
      · exact ne rfl
      · exact (mem_filter.mp h').2.2 ⟨_,edge.symm,e⟩
    · exact (mem_filter.mp h).2.2 ⟨y,(near y hy).symm,e.symm⟩
  have dis : Disjoint (I.erase i) (insert z P) := by
    refine disjoint_left.mpr fun x hx hy => ?_
    rcases mem_insert.mp hy with rfl|h
    · exact out (mem_of_mem_erase hx)
    exact disjoint_left.mp data.dis (mem_of_mem_erase hx)
      (mem_filter.mp (mem_filter.mp h).1).1
  have left : G.IsIndepSet (I.erase i) := fun _ ha _ hb =>
    data.ind (mem_of_mem_erase ha) (mem_of_mem_erase hb)
  have count := cap _ (safe_union_of_independent left ind (by
    intro a ha x hx
    rcases mem_insert.mp hx with rfl|h
    · exact miss a (mem_of_mem_erase ha)
    exact no a ha x h))
  rw [card_union_of_disjoint dis,card_insert_of_notMem nz,card_erase_of_mem ic,data.ic,
    show P.card = 2 from data.single i hi] at count
  omega

theorem marked_anchor_limits (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13) (X : SharedRoot G v 13) :
    12 ≤ bareDegree G v + X.I.card → 0 < G.degree v - bareDegree G v →
      bareDegree G v - highBareContacts G v ≤ 5 := by
  intro size marked
  by_contra! bad
  obtain ⟨I,L,ind,sub,out,low,bare,ic,lc,near,selected⟩ := retained_witness X
  have limits := retained_anchor_limits h4 cap X
  have exactI : I.card = 12 := by omega
  have exactL : L.card = 6 := by omega
  have pos : 0 < X.I.card := by
    have := original_partition G v
    have := marked_original_ne_one G v
    have hd : G.degree v ≤ 13 := by
      simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 v)
    omega
  obtain ⟨i,hi⟩ := card_pos.mp pos
  obtain ⟨vi,nb⟩ := X.selected i hi
  obtain ⟨z,zv,zi⟩ := Classical.byContradiction fun hn => nb ⟨vi,hn⟩
  obtain ⟨U,data,_⟩ := six_anchor_equality h4 cap ind sub out low bare exactI exactL
  refine data.no_contact cap (selected hi) (z := z) ?_ ?_ zi.symm
  · exact fun hz => ind hz (mem_sdiff.mp (selected hi)).1 zi.ne zi
  · exact fun a ha az => az.2 ⟨v,near a ha,zv.symm⟩

#print axioms SixAnchor.no_contact
#print axioms marked_anchor_limits
end Erdos151.Order67.G11
