import Order67G11CoreDiamondBits

/-! A fixed colouring of all exterior edges determines one column of
the table. Every state of its chosen row has an actual spoke colouring. -/
namespace Erdos151.Order67.G11Core.Diamond
open Excess

set_option maxHeartbeats 120000

theorem okSwap {a b c : Bool} (h : ok a b c = true) : ok b a c = true := by
  cases a <;> cases b <;> cases c <;> first | rfl | contradiction

private theorem edge_ok {p q : Bool} {b t : Nat} (ht : full.testBit t = true)
    (hi : (if p != q then full else if p then full ^^^ b else b).testBit t = true) :
    ok p q (b.testBit t) = true := by
  cases p <;> cases q <;> cases e : b.testBit t <;>
    simp [ok,Nat.testBit_xor,ht,e] at hi ⊢

theorem exterior {bank : List Nat} (hbank : bankOK bank = true)
    (E : List Edge) (size : E.length ≤ 9) (c : V → V → Bool) :
    ∃ t < 512, ∀ s, (allowed bank E s).testBit t = true →
      ∀ i j, (i,j) ∈ E → ok (bit s i.val) (bit s j.val) (c i j) = true := by
  let c' (k : Nat) := match E[k]? with
    | some (i,j) => c i j
    | none => false
  let t := pack (List.range 9) c' &&& 511
  have ht : t < 512 := Nat.lt_of_le_of_lt Nat.and_le_right (by decide : 511 < 512)
  refine ⟨t,ht,?_⟩
  intro s hs i j he
  obtain ⟨k,hk,eq⟩ := List.mem_iff_getElem.mp he
  have mem : ((i,j),k) ∈ E.zipIdx := by
    refine List.mem_iff_getElem.mpr ⟨k,by simpa using hk,?_⟩
    rw [List.getElem_zipIdx,eq,Nat.zero_add]
  have lk := Nat.lt_of_lt_of_le hk size
  have atT : t.testBit k = c i j := by
    apply Bool.eq_iff_iff.mpr
    unfold t
    change (_ &&& (2^9-1) : Nat).testBit k = true ↔ _
    rw [Nat.testBit_and,Nat.testBit_two_pow_sub_one,decide_eq_true lk,Bool.and_true,at_pack]
    simp [lk,c',List.getElem?_eq_getElem hk,eq]
  have flag := beq_iff_eq.mp (List.all_eq_true.mp
    (List.all_eq_true.mp hbank k (List.mem_range.mpr lk)) t (List.mem_range.mpr ht))
  unfold allowed at hs
  have good := (at_all _ _ t ht).mp hs ((i,j),k) mem
  have all : full.testBit t = true := by
    change (2^512-1 : Nat).testBit t = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true ht]
  change (if s.testBit i.val != s.testBit j.val then full else
    if s.testBit i.val then full ^^^ bank[k]?.getD 0 else bank[k]?.getD 0).testBit t = true at good
  rw [atT] at flag
  rw [← flag]
  exact edge_ok all good

def Unique (P : List Pin) := ∀ i j k, (i,k) ∈ P → (j,k) ∈ P → i = j

theorem realize {P : List Pin} (unique : Unique P) {s a : Nat}
    (eq : (a &&& anyBits P (fun p => 2^p.2)) = subword P s)
    (i k) (h : (i,k) ∈ P) : bit s i.val = bit a k := by
  have active : (anyBits P (fun p => 2^p.2)).testBit k = true :=
    (at_any _ _ k).mpr ⟨(i,k),h,by simp⟩
  have hit := congrArg (fun x : Nat => x.testBit k) eq
  rw [Nat.testBit_and,active,Bool.and_true] at hit
  apply Bool.eq_iff_iff.mpr
  unfold bit
  rw [hit,subword,at_any]
  constructor
  · intro u
    exact ⟨(i,k),h,by simp [u]⟩
  · rintro ⟨⟨j,l⟩,hj,w⟩
    change (if s.testBit j.val then 2^l else 0 : Nat).testBit k = true at w
    split at w
    next e =>
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at w
      subst l
      exact (unique i j k h hj).symm ▸ e
    next => simp at w

def Achieves (A : Rel) (B : List V) (P : List Pin) (c : V → V → Bool) (u : Nat) :=
  ∃ s : Nat, (∀ i j, i ∉ B → j ∉ B → A i j = true →
    ok (bit s i.val) (bit s j.val) (c i j) = true) ∧
    ∀ i k, (i,k) ∈ P → bit s i.val = bit u k

theorem at_covered {bank : List Nat} (hbank : bankOK bank = true)
    {A : Rel} {B : List V} {P : List Pin} (unique : Unique P)
    (c : V → V → Bool) (sym : ∀ i j, c i j = c j i)
    (irr : ∀ i, A i i = false) (comm : ∀ i j, A i j = A j i)
    {Z : List (List Nat)} {r : Nat} (size : (extEdges A B).length ≤ 9)
    (hc : covered Z (available (make bank (extEdges A B) B) P r) = true) :
    ∃ L ∈ Z, ∀ u ∈ L, Achieves A B P c u := by
  obtain ⟨t,ht,get⟩ := exterior hbank _ size c
  unfold covered at hc
  have hit := congrArg (fun x : Nat => x.testBit t) (beq_iff_eq.mp hc)
  have all : full.testBit t = true := by
    change (2^512-1 : Nat).testBit t = true
    rw [Nat.testBit_two_pow_sub_one,decide_eq_true ht]
  rw [all] at hit
  obtain ⟨L,hL,z⟩ := (at_any _ _ _).mp hit
  refine ⟨L,hL,?_⟩
  intro u hu
  have p := (at_all _ _ t ht).mp z u hu
  unfold available at p
  obtain ⟨_,k⟩ := unpack_range r _ u t p
  obtain ⟨w,hw,k⟩ := (at_any _ _ _).mp k
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp hw
  obtain ⟨s,_,rfl⟩ := List.mem_map.mp hd
  split at k
  next ok' =>
    refine ⟨s,?_,realize unique (beq_iff_eq.mp ok')⟩
    have ordered (i j : V) (hi : i ∉ B) (hj : j ∉ B) (e : A i j = true) (lt : i < j) :
        ok (bit s i.val) (bit s j.val) (c i j) = true := by
      apply get s k i j
      refine List.mem_filter.mpr ⟨?_,by simp [hi,hj,e]⟩
      exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,
        List.mem_map.mpr ⟨i,List.mem_filter.mpr ⟨List.mem_finRange i,decide_eq_true lt⟩,rfl⟩⟩
    intro i j hi hj e
    rcases Nat.lt_trichotomy i.val j.val with lt|eq|gt
    · exact ordered i j hi hj e lt
    · exact (Bool.false_ne_true ((irr j).symm.trans ((Fin.ext eq : i = j) ▸ e))).elim
    · have h := ordered j i hj hi ((comm j i).trans e) gt
      rw [sym i j]
      exact okSwap h
  next => simp at k

#print axioms at_covered
end Erdos151.Order67.G11Core.Diamond
