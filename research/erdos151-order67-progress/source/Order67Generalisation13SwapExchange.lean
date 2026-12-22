import Order67Generalisation13SwapCensus

/-! Exchange a private vertex for its anchor in the original graph. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {G : Graph} {v r p : Fin 67} {A : Finset (Fin 67)}

def exchange (A : Finset (Fin 67)) (r p : Fin 67) := insert p (A.erase r)

theorem private_misses (hr : r∈A) (hp : p∈fibre G v A r) :
    ∀ z∈A.erase r, ¬G.Adj z p := by
  have h := (mem_filter.mp hp).2
  obtain ⟨u,hu⟩ := card_eq_one.mp h.2.2
  have eq (z) (hz : z∈A) (e : G.Adj z p) : z=u :=
    mem_singleton.mp (hu ▸ (show z∈A.filter fun a => G.Adj a p from mem_filter.mpr ⟨hz,e⟩))
  exact fun z hz e => (mem_erase.mp hz).1 ((eq z (mem_erase.mp hz).2 e).trans (eq r hr h.2.1).symm)

theorem Basis.exchange_basis (ba : Basis G v A) (hr : r∈A) (hp : p∈fibre G v A r) :
    Basis G v (exchange A r p) := by
  obtain ⟨hx,he,had,_⟩ := mem_filter.mp hp
  have np : p∉A := fun h => ba.ind hr h had.ne had
  have skip := private_misses hr hp
  refine ⟨insert_subset hx ((erase_subset _ _).trans ba.sub),?_,?_,?_⟩
  · rw [exchange,card_insert_of_notMem (fun h => np (mem_erase.mp h).2),card_erase_of_mem hr,ba.size]
  · intro x hx y hy ne xy
    change x∈exchange A r p at hx
    change y∈exchange A r p at hy
    rcases mem_insert.mp hx with h|h <;> rcases mem_insert.mp hy with k|k
    · exact ne (h.trans k.symm)
    · exact skip y k (h ▸ xy.symm)
    · exact skip x h (k ▸ xy)
    · exact ba.ind (mem_erase.mp h).2 (mem_erase.mp k).2 ne xy
  · intro x hx
    rcases mem_insert.mp hx with e|e
    · exact e.symm ▸ he
    exact ba.zero x (mem_erase.mp e).2

theorem score_after_exchange (ba : Basis G v A) (hr : r∈A)
    (hp : p∈fibre G v A r) (br : Bare G r p)
    {x : Fin 67} (rx : G.Adj r x) :
    score G v (exchange A r p) x + 1 = score G v A x := by
  have px : ¬ G.Adj p x := fun h => br.2 ⟨x,rx.symm,h.symm⟩
  have eq : (exchange A r p).filter (fun z => G.Adj z x) =
      (A.filter fun z => G.Adj z x).erase r := by
    ext z
    simp only [exchange,mem_filter,mem_insert,mem_erase]
    by_cases h : z=p
    · subst z; simp [px]
    simp [h,and_assoc]
  have h := card_pos.mpr (show ∃ z, z∈A.filter fun y => G.Adj y x from ⟨r,mem_filter.mpr ⟨hr,rx⟩⟩)
  unfold score hit
  rw [eq,card_erase_of_mem (mem_filter.mpr ⟨hr,rx⟩)]
  omega

theorem labels_cover {D L : Finset (Fin 67)} (f : Fin 67 → Finset (Fin 67))
    (size : L.card≤ D.card) (one : ∀ t∈L, (f t).card≤1)
    (cover : ∀ x∈D, ∃ t∈L, x∈f t) : ∀ t∈L, ∃ x∈D, x∈f t := by
  intro t ht
  by_contra! none
  have sub : D⊆(L.erase t).biUnion f := by
    intro x hx
    obtain ⟨u,hu,h⟩ := cover x hx
    exact mem_biUnion.mpr ⟨u,mem_erase.mpr ⟨fun e => none x hx (e ▸ h),hu⟩,h⟩
  have low := (card_le_card sub).trans card_biUnion_le
  have hi := sum_le_sum (s:=L.erase t) (fun x hx => one x (mem_erase.mp hx).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem ht] at hi
  have := card_pos.mpr ⟨t,ht⟩
  omega

#print axioms private_misses
#print axioms Basis.exchange_basis
#print axioms score_after_exchange
#print axioms labels_cover
end
end Erdos151.Order67.G13.Swap
