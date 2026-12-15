import Order67G11CoreSizeEightSound
import Order67G11CoreSizePull

/-! Maximise the label code among all eight-position listings of the
remainder whose first three vertices form a triangle. -/
namespace Erdos151.Order67.G11Core
open Finset SimpleGraph RootedColoring Orient
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)}

private theorem choose_order (R : Finset (Fin n))
    (e : Eight.V → Fin n) (cover : ∀ x ∈ R, ∃ i, e i = x)
    (ab : Q.Adj (e 0) (e 1)) (ac : Q.Adj (e 0) (e 2)) (bc : Q.Adj (e 1) (e 2)) :
    ∃ (f : Eight.V → Fin n) (r : Fin n → Eight.V), (∀ x ∈ R, f (r x) = x) ∧
      Q.Adj (f 0) (f 1) ∧ Q.Adj (f 0) (f 2) ∧ Q.Adj (f 1) (f 2) ∧
      Eight.Maximal (Q.comap f) := by
  let C : Finset (Eight.V → Fin n) := univ.filter fun f =>
    (∀ x ∈ R, ∃ i, f i = x) ∧ Q.Adj (f 0) (f 1) ∧ Q.Adj (f 0) (f 2) ∧ Q.Adj (f 1) (f 2)
  have mem : e ∈ C := mem_filter.mpr ⟨mem_univ _,cover,ab,ac,bc⟩
  obtain ⟨f,hf,best⟩ := exists_max_image C (fun f => Eight.weight (Q.comap f)) ⟨e,mem⟩
  obtain ⟨onto,a,b,c⟩ := (mem_filter.mp hf).2
  let r (x : Fin n) := if h : x ∈ R then Classical.choose (onto x h) else 0
  refine ⟨f,r,?_,a,b,c,?_⟩
  · intro x hx
    rw [show r x = _ from dif_pos hx]
    exact Classical.choose_spec (onto x hx)
  · intro g surj ga gb gc
    apply best (f ∘ g)
    refine mem_filter.mpr ⟨mem_univ _,?_,ga,gb,gc⟩
    intro x hx
    obtain ⟨i,hi⟩ := onto x hx
    obtain ⟨j,rfl⟩ := surj i
    exact ⟨j,hi⟩

private theorem index_eight {a b c : Fin n} (R : Finset (Fin n))
    (size : R.card ≤ 8) (tri : Q.IsNClique 3 {a,b,c}) (sub : ({a,b,c} : Finset (Fin n)) ⊆ R) :
    ∃ (e : Eight.V → Fin n), (∀ x ∈ R, ∃ i, e i = x) ∧ e 0 = a ∧ e 1 = b ∧ e 2 = c := by
  let U := R \ {a,b,c}
  have us : U.card = R.card - 3 := by
    unfold U
    rw [card_sdiff_of_subset sub,tri.2]
  let e (i : Eight.V) := if i.val = 0 then a else if i.val = 1 then b else if i.val = 2 then c
    else if h : i.val-3 < U.card then (U.equivFin.symm ⟨i.val-3,h⟩).val else a
  refine ⟨e,?_,rfl,rfl,rfl⟩
  intro x hx
  by_cases h : x ∈ ({a,b,c} : Finset (Fin n))
  · simp only [mem_insert,mem_singleton] at h
    rcases h with rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
  let j := U.equivFin ⟨x,mem_sdiff.mpr ⟨hx,h⟩⟩
  refine ⟨⟨j.val+3,by have := j.isLt; omega⟩,?_⟩
  simp [e,j]

private theorem comap_four (h4 : Q.CliqueFree 4) (e : Eight.V → Fin n) :
    (Q.comap e).CliqueFree 4 := by
  intro T h
  apply h4 (T.image e)
  constructor
  · intro x hx y hy ne
    obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
    obtain ⟨b,hb,rfl⟩ := mem_image.mp hy
    exact h.1 ha hb (fun eq => ne (congrArg e eq))
  · refine (card_image_of_injOn ?_).trans h.2
    intro a ha b hb eq
    by_contra ne
    exact (show Q.Adj (e a) (e b) from h.1 ha hb ne).ne eq


theorem Critical.size_of_eight (core : Critical G Q) (t : Eight.Plan)
    (ok : Eight.valid (initial 8) 0 t = true) (v : Fin n) : Q.degree v + 10 ≤ (active Q).card := by
  by_cases hv : v ∈ active Q
  case neg =>
    have := core.order
    simp [active] at hv
    omega
  by_contra! tiny
  let R := active Q \ insert v (Q.neighborFinset v)
  have sub : insert v (Q.neighborFinset v) ⊆ active Q :=
    insert_subset hv (fun z hz => active_of_adj ((Q.mem_neighborFinset _ _).mp hz))
  have size : R.card ≤ 8 := by
    unfold R
    rw [card_sdiff_of_subset sub,card_insert_of_notMem (Q.notMem_neighborFinset_self v),
      Q.card_neighborFinset_eq_degree]
    omega
  have miss {x y z} (xy : Q.Adj x y) (yz : Q.Adj y z) (zx : Q.Adj z x)
      (vx : Q.Adj v x) (vy : Q.Adj v y) (vz : Q.Adj v z) : False :=
    no_adj_on_common_pair core.four xy vx.symm vy.symm zx.symm yz vz
  have tri : ∃ T, T ⊆ R ∧ Q.IsNClique 3 T := by
    by_contra h
    apply core.no
    apply good_after_one core.four v (fun z => decide (Q.Adj v z))
    intro a b c av bv cv ab bc ca p q
    have e : Q.Adj v a ↔ Q.Adj v b := by simpa using p
    have f : Q.Adj v b ↔ Q.Adj v c := by simpa using q
    by_cases va : Q.Adj v a
    · exact miss ab bc ca va (e.mp va) (f.mp (e.mp va))
    have vb := mt e.mpr va
    have vc := mt f.mpr vb
    refine h ⟨{a,b,c},?_,is3Clique_triple_iff.mpr ⟨ab,ca.symm,bc⟩⟩
    simp [R,insert_subset_iff,active_of_adj ca,active_of_adj ab,active_of_adj bc,av,bv,cv,va,vb,vc]
  obtain ⟨T,st,ht⟩ := tri
  obtain ⟨a,b,c,ab,ac,bc,rfl⟩ := is3Clique_iff.mp ht
  obtain ⟨e,onto,ea,eb,ec⟩ := index_eight R size ht st
  obtain ⟨f,r,right,u,z,w,best⟩ := choose_order (Q:=Q) R e onto
    (by rwa [ea,eb]) (by rwa [ea,ec]) (by rwa [eb,ec])
  obtain ⟨p,hp⟩ := Eight.canonical_sound t ok (comap_four core.four f) best u z w
  apply core.no
  refine good_of_oriented_remainder core.four R v (by simp [R]) ?_ ?_ f r right p hp
  · intro x hx adj
    exact (mem_sdiff.mp hx).2 (mem_insert_of_mem ((Q.mem_neighborFinset _ _).mpr adj))
  · intro x y z hx hy hz xy yz zx
    by_contra! none
    have near {i j} (ne : i ≠ v) (adj : Q.Adj j i) (out : i ∉ R) : Q.Adj v i := by
      by_contra h
      exact out (mem_sdiff.mpr ⟨active_of_adj adj,by simp [ne,h]⟩)
    exact miss xy yz zx (near none.1 zx hx)
      (near none.2.1 xy hy) (near none.2.2 yz hz)

#print axioms Critical.size_of_eight
end Erdos151.Order67.G11Core
