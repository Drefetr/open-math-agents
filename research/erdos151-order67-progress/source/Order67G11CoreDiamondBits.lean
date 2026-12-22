import Order67G11CoreDiamondCheck

/-! Read a successful bit from each packed disjunction. -/
namespace Erdos151.Order67.G11Core.Diamond
open Excess

theorem at_any {α : Type} (L : List α) (f : α → Nat) (t : Nat) :
    (anyBits L f).testBit t = true ↔ ∃ x ∈ L, (f x).testBit t = true := by
  induction L with
  | nil => simp [anyBits]
  | cons x L ih =>
    change (f x ||| anyBits L f).testBit t = true ↔ _
    simp [Nat.testBit_or,ih]

theorem at_all {α : Type} (L : List α) (f : α → Nat) (t : Nat) (h : t < 512) :
    (allBits L f full).testBit t = true ↔ ∀ x ∈ L, (f x).testBit t = true := by
  induction L with
  | nil =>
    change (2^512-1 : Nat).testBit t = true ↔ _
    rw [Nat.testBit_two_pow_sub_one]
    simp [h]
  | cons x L ih =>
    change (f x &&& allBits L f full).testBit t = true ↔ _
    simp [Nat.testBit_and,ih]

theorem at_pack (L : List Nat) (f : Nat → Bool) (t : Nat) :
    (pack L f).testBit t = true ↔ t ∈ L ∧ f t = true := by
  rw [pack,at_any]
  constructor
  · rintro ⟨x,hx,ok⟩
    split at ok
    next a =>
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at ok
      exact ok ▸ And.intro hx a
    next => simp at ok
  · rintro ⟨hx,u⟩
    exact ⟨t,hx,by simp [u]⟩

theorem unpack (K : List Nat) (f : Nat → Nat) (i t : Nat)
    (hit : ((K.map f)[i]?.getD 0).testBit t = true) : i < K.length ∧ (f (K[i]?.getD 0)).testBit t = true := by
  by_cases h : i < K.length
  · simpa [h,List.getElem?_eq_getElem h] using hit
  · simp [List.getElem?_eq_none (Nat.le_of_not_gt h)] at hit

theorem unpack_range (r : Nat) (f : Nat → Nat) (i t : Nat)
    (hit : (((List.range r).map f)[i]?.getD 0).testBit t = true) :
    i < r ∧ (f i).testBit t = true := by
  obtain ⟨h,y⟩ := unpack _ _ _ _ hit
  refine ⟨by simpa using h,?_⟩
  simpa [List.getElem?_eq_getElem h] using y

theorem at_center {X : List (List Nat)} {F A D : List Nat}
    (valid : centerOK X F = true) (a : A ∈ X) (d : D ∈ X)
    (i j : Nat) (hi : i < F.length) (hj : j < F.length) :
    ∃ u ∈ A, ∃ v ∈ D, ∃ r, wins F u v i j r = true := by
  simp only [centerOK,Bool.and_eq_true,decide_eq_true_eq] at valid
  have small := valid.1.1
  have t := beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp valid.2 A a) D d)
  let pos := 10*i+j
  have lt : pos < 100 := by unfold pos; omega
  have hit := congrArg (fun x : Nat => x.testBit pos) t
  simp only [Nat.testBit_and,Nat.testBit_two_pow_sub_one,lt,decide_true,Bool.and_true] at hit
  obtain ⟨v,hv,w⟩ := (at_any _ _ _).mp hit
  rw [Nat.testBit_shiftRight] at w
  obtain ⟨u,hu,z⟩ := (at_any _ _ _).mp w
  obtain ⟨_,q⟩ := unpack_range 32 (row F) u _ z
  obtain ⟨_,q⟩ := (at_pack _ _ _).mp q
  obtain ⟨r,_,e⟩ := List.any_eq_true.mp q
  refine ⟨u,hu,v,hv,r,?_⟩
  rw [show (100*v+pos)/100 = v by omega,
      show (100*v+pos)%100/10 = i by unfold pos; omega,
      show (100*v+pos)%10 = j by unfold pos; omega] at e
  exact e

theorem at_leaf {Z : List (List Nat)} {F L : List Nat}
    (valid : leafOK Z F = true) (h : L ∈ Z) :
    ∃ i < F.length, ∀ u v k r, (B F i).testBit (leafCode u v k r) = false →
      ∃ t ∈ L, ∃ p q, joins t u v k k p q r = true := by
  obtain ⟨m,hm,ok⟩ := List.any_eq_true.mp (List.all_eq_true.mp valid L h)
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp hm
  refine ⟨i,hi,?_⟩
  intro u v k r miss
  let x := (u >>> k) % 4
  let y := (v >>> k) % 4
  have hx := List.mem_range.mpr (show x < 4 from Nat.mod_lt _ (by decide))
  have hy := List.mem_range.mpr (show y < 4 from Nat.mod_lt _ (by decide))
  have e := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp ok x hx) y hy)
    r (by cases r <;> simp [colors])
  change (B F i).testBit (x+4*y+16*r.toNat) = false at miss
  rw [B,List.getElem?_eq_getElem hi,Option.getD_some] at miss
  rw [miss,Bool.false_or] at e
  obtain ⟨t,ht,g⟩ := List.any_eq_true.mp e
  obtain ⟨p,_,g⟩ := List.any_eq_true.mp g
  obtain ⟨q,_,g⟩ := List.any_eq_true.mp g
  refine ⟨t,ht,p,q,?_⟩
  have take (a j : Nat) (small : j < 2) : bit ((a >>> k) % 4) j = bit a (k+j) := by
    change ((_ >>> _) % 2^2 : Nat).testBit j = _
    rw [Nat.testBit_mod_two_pow,decide_eq_true small,Bool.true_and,Nat.testBit_shiftRight]
    rfl
  simpa only [joins,x,y,Nat.zero_add,take u 0 (by decide),take u 1 (by decide),
    take v 0 (by decide),take v 1 (by decide),Nat.add_zero] using g

theorem combine {X Z : List (List Nat)} {F A D L M : List Nat}
    (valid : centerOK X F = true) (leaf : leafOK Z F = true)
    (ha : A ∈ X) (hd : D ∈ X) (hl : L ∈ Z) (hm : M ∈ Z) :
    ∃ u ∈ A, ∃ v ∈ D, ∃ t ∈ L, ∃ s ∈ M, ∃ r p q a b, ok r (bit u 0) (bit v 0) = true ∧
      joins t u v 1 1 p q r = true ∧ joins s u v 3 3 a b r = true := by
  obtain ⟨i,hi,fi⟩ := at_leaf leaf hl
  obtain ⟨j,hj,fj⟩ := at_leaf leaf hm
  obtain ⟨u,hu,v,hv,r,e⟩ := at_center valid ha hd i j hi hj
  simp only [wins,Bool.and_eq_true,Bool.not_eq_true'] at e
  obtain ⟨t,ht,p,q,g⟩ := fi u v 1 r e.1.2
  obtain ⟨s,hs,a,b,h⟩ := fj u v 3 r e.2
  exact ⟨u,hu,v,hv,t,ht,s,hs,r,p,q,a,b,e.1.1,g,h⟩

#print axioms combine
end Erdos151.Order67.G11Core.Diamond
