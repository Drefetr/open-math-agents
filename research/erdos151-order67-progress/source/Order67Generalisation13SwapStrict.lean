import Order67Generalisation13SwapLabels

/-! If the anchor and private vertex share only one contact, replace it by the missed singleton. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
variable {G : Graph} {v a p i : Fin 67} {A : Finset (Fin 67)}

theorem strict_shared (rt : Root G v) (ba : Basis G v A) (ha : a∈A) (hp : p∈fibre G v A a)
    (ir : i∈represented G v A) (ai : G.Adj a i) (pi : G.Adj p i)
    (only : ∀ j∈G.neighborFinset v, G.Adj a j → G.Adj p j → j=i) : False := by
  classical
  obtain ⟨hi,m,hm⟩ := mem_filter.mp ir
  obtain ⟨mm,im⟩ := mem_filter.mp hm
  obtain ⟨mx,m1,m0⟩ := mem_filter.mp mm
  have bm := im.2 (rt.pure i hi)
  let S := G.neighborFinset v
  let B := insert m A
  have ma : m∉A := fun h => by have := ba.zero m h; omega
  have ind : G.IsIndepSet B := by
    intro x hx y hy ne xy
    rcases mem_insert.mp hx with h|h <;> rcases mem_insert.mp hy with k|k
    · exact ne (h.trans k.symm)
    · exact missed_avoids mm k (h ▸ xy.symm)
    · exact missed_avoids mm h (k ▸ xy)
    · exact ba.ind h k ne xy
  have safe := Erdos151.Pack_Clique151Pivot_good_neighborhood G rt.free v
  have restrict {U V : Finset (Fin 67)} (s : Safe G V) (h : U⊆V) : Safe G U :=
    ⟨fun x hx y hy z hz => s.1 x (h hx) y (h hy) z (h hz),fun x hx y hy => s.2 x (h hx) y (h hy)⟩
  have add (x) (hx : x∈B) : Safe G (insert x (S.erase i)) := by
    rcases mem_insert.mp hx with h|h
    · subst x
      have no : ¬Safe G (insert m S) := fun hs => hs.2 i (mem_insert_of_mem hi) m (mem_insert_self _ _) bm
      obtain ⟨y,hy,byx,repair⟩ := single_eligible_contact_repairable_of_not_addable safe no mx rfl m1
      have yi := eligible_unique_of_card_one m1 (mem_filter.mpr ⟨hi,im⟩)
        (mem_filter.mpr ⟨hy,bare_contact_eligible (bare_symm byx)⟩)
      subst y
      exact repair
    exact restrict (addable_of_zero_eligible safe (ba.sub h) (ba.zero x h))
      (insert_subset_insert _ (erase_subset _ _))
  have sub : B⊆outside G v := insert_subset mx ba.sub
  have dis : Disjoint (S.erase i) B := Finset.disjoint_left.mpr fun x h k =>
    (mem_filter.mp (sub k)).2.2 ((G.mem_neighborFinset _ _).mp (mem_erase.mp h).2)
  have base := independent_addable_union (restrict safe (erase_subset i S)) ind add
  obtain ⟨px,p0,ap,_⟩ := mem_filter.mp hp
  have pm : ¬G.Adj p m := fun h => bm.2 ⟨p,pi,h⟩
  have anchor (y) (hy : y∈B) (py : G.Adj p y) : y=a := by
    have ya := (mem_insert.mp hy).resolve_left (fun e => pm (e ▸ py))
    by_contra ne
    exact private_misses ha hp y (mem_erase.mpr ⟨ne,ya⟩) py.symm
  have np : p∉S.erase i∪B := by
    intro h
    rcases mem_union.mp h with h|h
    · exact (mem_filter.mp px).2.2 ((G.mem_neighborFinset _ _).mp (mem_erase.mp h).2)
    rcases mem_insert.mp h with e|h
    · subst p; omega
    exact ba.ind ha h ap.ne ap
  have nb (y) (hy : y∈S.erase i∪B) (b : Bare G p y) : False := by
    rcases mem_union.mp hy with h|h
    · have u : 0<eligibleCount G v p := card_pos.mpr
        ⟨y,mem_filter.mpr ⟨(mem_erase.mp h).2,bare_contact_eligible b⟩⟩
      omega
    have e := anchor y h b.1
    exact b.2 ⟨i,pi.symm,e.symm ▸ ai.symm⟩
  have cross (y) (hy : y∈S.erase i) (z) (hz : z∈B)
      (py : G.Adj p y) (pz : G.Adj p z) (yz : G.Adj y z) : False :=
    (mem_erase.mp hy).1 (only y (mem_erase.mp hy).2 ((anchor z hz pz) ▸ yz.symm) py)
  have tri (y) (hy : y∈S.erase i∪B) (z) (hz : z∈S.erase i∪B) :
      ¬(G.Adj p y ∧ G.Adj p z ∧ G.Adj y z) := by
    rintro ⟨py,pz,yz⟩
    rcases mem_union.mp hy with h|h <;> rcases mem_union.mp hz with k|k
    · exact (rt.pure y (mem_erase.mp h).2).2 ⟨z,((G.mem_neighborFinset _ _).mp (mem_erase.mp k).2).symm,yz.symm⟩
    · exact cross y h z k py pz yz
    · exact cross z k y h pz py yz.symm
    · exact ind h k yz.ne yz
  have u := rt.safe _ (safe_insert_compatible base np nb tri)
  change i∈S at hi
  rw [card_insert_of_notMem np,card_union_of_disjoint dis,card_erase_of_mem hi] at u
  have sc : S.card=9 := (G.card_neighborFinset_eq_degree v).trans rt.deg
  have bc : B.card=5 := by rw [show B=insert m A from rfl,card_insert_of_notMem ma,ba.size]
  omega

#print axioms strict_shared
end Erdos151.Order67.G13.Swap
