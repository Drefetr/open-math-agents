import Order67ThirteenHighTenNineMissing

/-! A single lost directed slot forces a witness for every unordered high pair. -/
namespace Erdos151.Order67.TenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (lows)
open scoped Classical
variable {G : Graph} {H J : Finset (Fin 67)} {x a b i u : Fin 67}

theorem NineRow.shared (r : NineRow G H J x) (few : (∑ z∈J∩H,slotLoss G H J z)≤1)
    (aj : a∈J∩H) (bj : b∈J∩H) (ab : a≠b) : Shared G H J a b := by
  by_contra no
  have rev : ¬Shared G H J b a := by
    rintro ⟨v,vo,vb,va,hit⟩
    exact no ⟨v,vo,va,vb,fun z zj vz => (hit z zj vz).symm⟩
  have fa := r.absent_bound aj {b} (singleton_subset_iff.mpr (mem_erase.mpr ⟨ab.symm,bj⟩))
    (fun z hz => (mem_singleton.mp hz).symm ▸ no)
  have fb := r.absent_bound bj {a} (singleton_subset_iff.mpr (mem_erase.mpr ⟨ab,aj⟩))
    (fun z hz => (mem_singleton.mp hz).symm ▸ rev)
  have sub : ({a,b} : Finset (Fin 67))⊆J∩H := insert_subset aj (singleton_subset_iff.mpr bj)
  have le := sum_le_sum_of_subset (f:=slotLoss G H J) sub
  rw [sum_insert (by simp [ab]),sum_singleton] at le
  rw [card_singleton] at fa fb
  omega

theorem NineRow.no_high_triple (r : NineRow G H J x) (few : (∑ z∈J∩H,slotLoss G H J z)≤1)
    (aj : a∈J∩H) (bj : b∈J∩H) (ij : i∈J∩H) (ab : a≠b) (ia : i≠a) (ib : i≠b)
    (pure : PureAt G a) (uo : u∈lows H \ J)
    (ua : G.Adj u a) (ub : G.Adj u b) (ui : G.Adj u i)
    (only : ∀ z∈J,G.Adj u z → z=i ∨ z=a ∨ z=b) : False := by
  obtain ⟨v,vo,va,vb,pv⟩ := r.shared few aj bj ab
  obtain ⟨w,wo,wa,wi,pw⟩ := r.shared few aj ij ia.symm
  have uv : u≠v := fun e => (pv i (mem_inter.mp ij).1 (e ▸ ui)).elim ia ib
  have uw : u≠w := fun e => (pw b (mem_inter.mp bj).1 (e ▸ ub)).elim ab.symm ib.symm
  have vw : v≠w := fun e => (pw b (mem_inter.mp bj).1 (e ▸ vb)).elim ab.symm ib.symm
  have aw := pure w wa.symm
  have adj := r.three_swap aj bj (mem_inter.mp ij).1 ab ia ib uo vo wo uv uw vw only
    (fun z zj vz => Or.inr (pv z zj vz)) (fun z zj wz => (pw z zj wz).symm.imp_right Or.inl)
    (fun h => aw.2 ⟨u,ua,h⟩) (fun h => aw.2 ⟨v,va,h⟩)
  exact (pure v va.symm).2 ⟨u,ua,adj⟩

#print axioms NineRow.shared
#print axioms NineRow.no_high_triple
end Erdos151.Order67.TenSlack
