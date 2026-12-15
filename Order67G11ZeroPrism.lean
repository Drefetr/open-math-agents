import Order67G11ZeroPrismMatch

/-! A supported pair of triangles on six zero-contact outsiders
forces the prism configuration under the defect budget. -/
namespace Erdos151.Order67.G11.PureAnchor

open Finset SimpleGraph
open scoped Classical
local notation "PrismV" => Fin 67

namespace Prism

variable {G : SimpleGraph PrismV} {x a b c : PrismV} {T U : Finset PrismV}

theorem Row.cross_labels (R : Row G x T) (R' : Row G x U) (H : Tight G x)
    (sep : Disjoint T U) (ha : a ∈ T) (hb : b ∈ U) (e : G.Adj a b) :
    labels G x a = labels G x b := by
  obtain ⟨c,hc,f,eq⟩ := R.across R' H sep ha
  have size := card_union_add_card_inter (labels G x a) (labels G x b)
  have sub := card_le_card (union_subset (label_sub G x a) (label_sub G x b))
  rw [R.two H ha,R'.two H hb] at size
  rw [H.three] at sub
  obtain ⟨y,hy⟩ := card_pos.mp (show 0 < (labels G x a ∩ labels G x b).card by omega)
  obtain ⟨ay,by'⟩ := mem_inter.mp hy
  have cy : y ∈ labels G x c := eq ▸ ay
  by_cases bc : b = c
  · exact bc.symm ▸ eq
  exact (free_J G x y H.h4 a (inJ ay) b (inJ by') c (inJ cy)
    ⟨e,f,(R'.edge b hb c hc bc).1⟩).elim

theorem Row.comparable (R : Row G x T) (R' : Row G x U) (H : Tight G x)
    (sep : Disjoint T U) (ha : a ∈ T) (hb : b ∈ U) (e : G.Adj a b) :
    A G x a ⊆ A G x b ∨ A G x b ⊆ A G x a := by
  have eq := R.cross_labels R' H sep ha hb e
  by_contra! no
  obtain ⟨y,ay,by'⟩ := not_subset.mp no.1
  obtain ⟨q,bq,aq⟩ := not_subset.mp no.2
  have jy : a ∈ J G x y := mem_filter.mpr ⟨R.sub ha,(mem_filter.mp ay).2⟩
  have jq : b ∈ J G x q := mem_filter.mpr ⟨R'.sub hb,(mem_filter.mp bq).2⟩
  have my : y ∉ major G x := fun m => by' (label_A G x b (eq ▸
    (show y ∈ labels G x a from mem_filter.mpr ⟨m,jy⟩)))
  have mq : q ∉ major G x := fun m => aq (label_A G x a (eq.symm ▸
    (show q ∈ labels G x b from mem_filter.mpr ⟨m,jq⟩)))
  have yq := H.same_extra (H.exception (mem_filter.mp ay).1 jy my)
    (H.exception (mem_filter.mp bq).1 jq mq)
  exact aq (yq ▸ ay)

theorem Row.load (R : Row G x T) (R' : Row G x U) (H : Tight G x)
    (sep : Disjoint T U) (ha : a ∈ T) : 5 ≤ rZ G x a + (A G x a).card := by
  obtain ⟨b,hb,c,hc,ab,ac,bc⟩ := R.others ha
  obtain ⟨d,hd,ad,_⟩ := R.across R' H sep ha
  have bd : b ≠ d := fun e => disjoint_left.mp sep (e ▸ hb) hd
  have cd : c ≠ d := fun e => disjoint_left.mp sep (e ▸ hc) hd
  have deg : 2 < rZ G x a := two_lt_card_iff.mpr ⟨b,c,d,
    mem_filter.mpr ⟨R.sub hb,(R.edge a ha b hb ab).1⟩,
    mem_filter.mpr ⟨R.sub hc,(R.edge a ha c hc ac).1⟩,
    mem_filter.mpr ⟨R'.sub hd,ad⟩,bc,bd,cd⟩
  have num := card_le_card (label_A G x a)
  rw [R.two H ha] at num
  omega

noncomputable def bank (p : Fin 6 ↪ PrismV) (r : Nat) : Finset PrismV :=
  (univ.filter fun i : Fin 6 => i.val / 3 = r).map p

theorem bank_mem (p : Fin 6 ↪ PrismV) (i : Fin 6) : p i ∈ bank p (i.val / 3) :=
  mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,rfl⟩,rfl⟩

theorem bank_disjoint (p : Fin 6 ↪ PrismV) {r s : Nat} (ne : r ≠ s) :
    Disjoint (bank p r) (bank p s) := by
  refine disjoint_left.mpr ?_
  intro a ha hb
  obtain ⟨i,hi,ia⟩ := mem_map.mp ha
  obtain ⟨j,hj,ja⟩ := mem_map.mp hb
  have ij := p.injective (ia.trans ja.symm)
  subst j
  exact ne ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)

end Prism

open Prism

theorem prism_structure {G : SimpleGraph PrismV} {x : PrismV}
    (h4 : G.CliqueFree 4) (pure : G.degree x = bareDegree G x)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (d : G.degree x = 11)
    (p : Fin 6 ↪ PrismV) (hz : ∀ i, p i ∈ Z G x)
    (hor : ∀ i j : Fin 6, i ≠ j → i.val/3 = j.val/3 →
      G.Adj (p i) (p j) ∧ ∃ y ∈ S G x, p i ∈ J G x y ∧ p j ∈ J G x y)
    (small : (∑ y ∈ S G x, m G x y) ≤ 7) :
    7 ≤ (full G x).card ∧
    (∀ i, 5 ≤ rZ G x (p i) + (A G x (p i)).card) ∧
    (∀ i j : Fin 6, i.val/3 ≠ j.val/3 → G.Adj (p i) (p j) →
      A G x (p i) ⊆ A G x (p j) ∨ A G x (p j) ⊆ A G x (p i)) := by
  have row (r : Nat) (hr : r ≤ 1) : Row G x (bank p r) := by
    constructor
    · rw [bank,card_map]
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl <;> decide
    · intro a ha
      obtain ⟨i,_,rfl⟩ := mem_map.mp ha
      exact hz i
    · intro a ha b hb ne
      obtain ⟨i,hi,rfl⟩ := mem_map.mp ha
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hb
      exact hor i j (fun e => ne (congrArg p e)) ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm)
  have B : Base G x := ⟨h4,pure,cap⟩
  have H := B.tight (row 0 (by decide)) (row 1 (by decide))
    (bank_disjoint p (by decide)) small
  refine ⟨H.full_card d,?_,?_⟩
  · intro i
    have r := row (i.val/3) (by omega)
    exact r.load (row (1-i.val/3) (by omega)) H (bank_disjoint p (by omega)) (bank_mem p i)
  · intro i j diff e
    exact (row (i.val/3) (by omega)).comparable (row (j.val/3) (by omega)) H
      (bank_disjoint p diff) (bank_mem p i) (bank_mem p j) e

#print axioms prism_structure
end Erdos151.Order67.G11.PureAnchor
