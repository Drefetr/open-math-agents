import Order67Generalisation13SwapExchange
import Order67Generalisation13SwapClean

/-! A full row outside the root covers every available singleton label after exchange. -/
namespace Erdos151.Order67.G13.Swap
open Finset SimpleGraph
open scoped Classical
noncomputable section
variable {G : Graph} {v r p i : Fin 67} {A : Finset (Fin 67)}

def groupAt (G : Graph) (v : Fin 67) (A : Finset (Fin 67)) (i : Fin 67) :=
  (missed G v A).filter (Eligible G v i)
def represented (G : Graph) (v : Fin 67) (A : Finset (Fin 67)) :=
  (G.neighborFinset v).filter fun i => (groupAt G v A i).Nonempty

structure Rules (G : Graph) (v : Fin 67) : Prop extends Root G v where
  atS : ∀ A, Basis G v A → ∀ i∈G.neighborFinset v, (groupAt G v A i).card≤1
  atA : ∀ A, Basis G v A → ∀ a∈A, (fibre G v A a).card≤1
  almost : ∀ A, Basis G v A → 8≤(represented G v A).card
  someClean : ∀ A, Basis G v A → ∃ a∈A, Clean G v A a
  allClean : ∀ A, Basis G v A → (represented G v A).card<9 → ∀ a∈A, Clean G v A a
  edge : ∀ A, Basis G v A → ∀ a∈A, Clean G v A a →
    ∀ i∈represented G v A, G.Adj a i → ∀ p∈fibre G v A a, Bare G a p

  share : ∀ A, Basis G v A → ∀ a∈A, Clean G v A a →
    ∀ p∈fibre G v A a, ¬Bare G a p → ∃ i∈G.neighborFinset v, G.Adj a i ∧ G.Adj p i

theorem missed_avoids {x : Fin 67} (hx : x∈missed G v A) {a} (ha : a∈A) : ¬G.Adj a x := by
  intro h
  have hpos : 0<hit G A x := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,h⟩⟩
  exact hpos.ne (mem_filter.mp hx).2.2.symm

theorem exchange_labels (rt : Rules G v) (ba : Basis G v A) (hr : r∈A)
    (cl : Clean G v A r) (hp : p∈fibre G v A r) (br : Bare G r p)
    (hi : i∈G.neighborFinset v) (ri : G.Adj r i) :
    let B := exchange A r p
    (∀ j∈(G.neighborFinset v).erase i, ∃ x∈groupAt G v B j, G.Adj r x) ∧
    (∀ a∈A.erase r, ∃ x∈fibre G v B a, G.Adj r x) := by
  classical
  intro B
  let S := G.neighborFinset v
  let D := ((outside G v).filter (G.Adj r)).erase p
  let L := S.erase i ∪ A.erase r
  let f (t : Fin 67) := if t∈S then groupAt G v B t else fibre G v B t
  have bb : Basis G v B := ba.exchange_basis hr hp
  have diff (t) (ht : t∈A.erase r) : t∉S := fun h =>
    (mem_filter.mp (ba.sub (mem_erase.mp ht).2)).2.2 ((G.mem_neighborFinset _ _).mp h)
  have pc : p∈(outside G v).filter (G.Adj r) :=
    mem_filter.mpr ⟨(mem_filter.mp hp).1,br.1⟩
  have size : L.card≤ D.card := by
    have u := card_union_le (S.erase i) (A.erase r)
    have sc : S.card=9 := (G.card_neighborFinset_eq_degree v).trans rt.deg
    change i∈S at hi
    rw [card_erase_of_mem hi,card_erase_of_mem hr,ba.size] at u
    unfold D
    rw [card_erase_of_mem pc]
    change L.card≤ load G v r-1
    change L.card≤ S.card-1+(4-1) at u
    have := cl.1
    omega
  have one (t) (ht : t∈L) : (f t).card≤1 := by
    unfold f
    rcases mem_union.mp ht with h|h
    · rw [if_pos (mem_erase.mp h).2]
      exact rt.atS B bb t (mem_erase.mp h).2
    · rw [if_neg (diff t h)]
      exact rt.atA B bb t (mem_insert_of_mem h)
  have cover (x) (hx : x∈D) : ∃ t∈L, x∈f t := by
    obtain ⟨ne,hh⟩ := mem_erase.mp hx
    obtain ⟨xx,rx⟩ := mem_filter.mp hh
    have old := cl.2.2.2 x xx rx
    have eq : score G v B x + 1 = score G v A x := score_after_exchange ba hr hp br rx
    have hitr : 1≤ hit G A x := card_pos.mpr ⟨r,mem_filter.mpr ⟨hr,rx⟩⟩
    have two : score G v A x=2 := by
      by_contra bad
      unfold score at old bad
      have mem : x∈fibre G v A r := mem_filter.mpr ⟨xx,by omega,rx,by omega⟩
      exact ne (card_le_one.mp cl.2.2.1.le x mem p hp)
    unfold score at eq
    unfold score at two
    by_cases ex : eligibleCount G v x=1
    · obtain ⟨j,hj,ej⟩ := eligible_mem_of_card_one ex
      have ji : j≠i := by
        intro e
        subst j
        exact (ej.2 (rt.pure i hi)).2 ⟨r,ri,rx⟩
      refine ⟨j,mem_union_left _ (mem_erase.mpr ⟨ji,hj⟩),?_⟩
      rw [show f j=groupAt G v B j from if_pos hj]
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨xx,ex,by omega⟩,ej⟩
    · have pos : 0<hit G B x := by omega
      obtain ⟨a,ha⟩ := card_pos.mp pos
      obtain ⟨ab,ax⟩ := mem_filter.mp ha
      have ha' : a∈A.erase r := (mem_insert.mp ab).resolve_left (fun e =>
        br.2 ⟨x,rx.symm,by rw [←e]; exact ax.symm⟩)
      refine ⟨a,mem_union_right _ ha',?_⟩
      rw [show f a=fibre G v B a from if_neg (diff a ha')]
      exact mem_filter.mpr ⟨xx,by omega,ax,by omega⟩
  have all := labels_cover f size one cover
  constructor
  · intro j hj
    obtain ⟨x,hx,h⟩ := all j (mem_union_left _ hj)
    rw [show f j=groupAt G v B j from if_pos (mem_erase.mp hj).2] at h
    exact ⟨x,h,(mem_filter.mp (mem_erase.mp hx).2).2⟩
  · intro a ha
    obtain ⟨x,hx,h⟩ := all a (mem_union_right _ ha)
    rw [show f a=fibre G v B a from if_neg (diff a ha)] at h
    exact ⟨x,h,(mem_filter.mp (mem_erase.mp hx).2).2⟩

#print axioms missed_avoids
#print axioms exchange_labels
end
end Erdos151.Order67.G13.Swap
