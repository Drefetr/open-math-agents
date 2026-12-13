import Order67Generalisation13SwapLabels

/-! A full exterior exchange forces one specific missing label and contacts with every other private vertex. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {G : Graph} {v r p i j a q : Fin 67} {A : Finset (Fin 67)}

theorem private_forces_gap (rt : Rules G v) (ba : Basis G v A) (hr : r∈A)
    (cl : Clean G v A r) (hp : p∈fibre G v A r) (br : Bare G r p)
    (hj : j∈G.neighborFinset v) (pj : G.Adj p j) : j∉represented G v A := by
  obtain ⟨i,vi,ri⟩ := rt.dom r (ba.sub hr)
  have hi := (G.mem_neighborFinset _ _).mpr vi
  have ne : j≠i := fun e => br.2 ⟨j,by rw [e]; exact ri.symm,pj.symm⟩
  obtain ⟨x,hx,rx⟩ := (exchange_labels rt ba hr cl hp br hi ri).1 j (mem_erase.mpr ⟨ne,hj⟩)
  intro rep
  obtain ⟨y,hy⟩ := (mem_filter.mp rep).2
  obtain ⟨ym,ey⟩ := mem_filter.mp hy
  have py : ¬G.Adj p y := fun h => (ey.2 (rt.pure j hj)).2 ⟨p,pj,h⟩
  have yb : y∈groupAt G v (exchange A r p) j := by
    obtain ⟨yx,ye,_⟩ := mem_filter.mp ym
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨yx,ye,card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr ?_)⟩,ey⟩
    intro z hz
    obtain ⟨hb,zy⟩ := mem_filter.mp hz
    rcases mem_insert.mp hb with h|h
    · exact py (h ▸ zy)
    · exact missed_avoids ym (mem_erase.mp h).2 zy
  have eq : x=y := card_le_one.mp (rt.atS _ (ba.exchange_basis hr hp) j hj) x hx y yb
  exact missed_avoids ym hr (eq ▸ rx)

theorem private_touches_private (rt : Rules G v) (ba : Basis G v A) (hr : r∈A)
    (cl : Clean G v A r) (hp : p∈fibre G v A r) (br : Bare G r p)
    (ha : a∈A.erase r) (hq : q∈fibre G v A a) : G.Adj p q := by
  obtain ⟨i,vi,ri⟩ := rt.dom r (ba.sub hr)
  obtain ⟨x,hx,rx⟩ := (exchange_labels rt ba hr cl hp br ((G.mem_neighborFinset _ _).mpr vi) ri).2 a ha
  have ha' := (mem_erase.mp ha).2
  have rq := private_misses ha' hq r (mem_erase.mpr ⟨(mem_erase.mp ha).1.symm,hr⟩)
  by_contra pq
  obtain ⟨qx,qe,aq,h1⟩ := mem_filter.mp hq
  have keep : q∈fibre G v (exchange A r p) a := by
    refine mem_filter.mpr ⟨qx,qe,aq,?_⟩
    have he : (exchange A r p).filter (fun z => G.Adj z q) = A.filter fun z => G.Adj z q := by
      ext z
      simp only [exchange,mem_filter,mem_insert,mem_erase]
      by_cases zp : z=p
      · subst z; simp [pq]
      by_cases zr : z=r
      · subst z; simp [rq]
      simp [zp,zr]
    unfold hit
    rw [he]
    exact h1
  have eq : x=q := card_le_one.mp (rt.atA _ (ba.exchange_basis hr hp) a (mem_insert_of_mem ha)) x hx q keep
  exact rq (eq ▸ rx)

theorem not_full (rt : Rules G v) (ba : Basis G v A) :
    (represented G v A).card<9 := by
  by_contra! many
  have eq : represented G v A=G.neighborFinset v :=
    eq_of_subset_of_card_le (filter_subset _ _) (by rw [G.card_neighborFinset_eq_degree,rt.deg]; exact many)
  obtain ⟨a,ha,cl⟩ := rt.someClean A ba
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<(fibre G v A a).card by rw [cl.2.2.1]; decide)
  obtain ⟨i,vi,ai⟩ := rt.dom a (ba.sub ha)
  have hi : i∈represented G v A := by rw [eq]; exact (G.mem_neighborFinset _ _).mpr vi
  have bare := rt.edge A ba a ha cl i hi ai p hp
  obtain ⟨j,vj,pj⟩ := rt.dom p (mem_filter.mp hp).1
  have hj := (G.mem_neighborFinset _ _).mpr vj
  exact private_forces_gap rt ba ha cl hp bare hj pj (by rw [eq]; exact hj)

#print axioms private_forces_gap
#print axioms private_touches_private
#print axioms not_full
end
end Erdos151.Order67.G13.Swap
