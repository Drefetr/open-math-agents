import order67_lean.master.PathTable
namespace Erdos151.Order67.Master.Heads
open Reduction Exterior41
open scoped Classical
variable {w d p : Nat} {i j k : I} {L : Graph I}

theorem union_iff {α : Type} {xs : List α} {f : α → Nat} :
    (union xs f).testBit w = true ↔ ∃ y ∈ xs, (f y).testBit w = true := by
  induction xs with
  | nil => simp [union]
  | cons x xs ih =>
    change (f x ||| union xs f).testBit w = true ↔ _
    simp [Nat.testBit_or,ih]

theorem plane_iff (k t x : Nat) :
    (plane k t).testBit x = true ↔ x < 2^t ∧ x.testBit k = true := by
  induction t generalizing x with
  | zero =>
    by_cases h : x = 0
    · simp [plane,h]
    have : 1 ≤ x := by omega
    simp [plane, Nat.not_lt_of_ge this]
  | succ t ih =>
    have e : 1 <<< t = 2^t := by rw [Nat.shiftLeft_eq,Nat.one_mul]
    rw [plane]
    simp only [e]
    split
    · subst k
      rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one,
        Bool.and_eq_true, decide_eq_true_eq,decide_eq_true_eq]
      constructor
      · rintro ⟨a,b⟩
        have c : x < 2^(t+1) := by rw [Nat.pow_succ]; omega
        exact ⟨c,Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt a c⟩
      rintro ⟨a,b⟩
      rw [Nat.pow_succ] at a
      exact ⟨Nat.le_of_not_gt (fun h => Bool.noConfusion (b.symm.trans
        (Nat.testBit_lt_two_pow h))),by omega⟩
    rename_i neq
    simp only [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
      decide_eq_true_eq,ih]
    have eq (lo : 2^t ≤ x) (hi : x < 2^(t+1)) : (x-2^t).testBit k = x.testBit k := by
      rcases Nat.lt_or_gt_of_ne neq with h|h
      · exact (Nat.testBit_two_pow_add_gt h _).symm.trans
          (congrArg (fun a => Nat.testBit a k) (Nat.add_sub_of_le lo))
      have upper := Nat.pow_le_pow_right (n := 2) (by decide) h
      rw [Nat.testBit_lt_two_pow (by omega),Nat.testBit_lt_two_pow (by omega)]
    rw [Nat.pow_succ] at eq ⊢
    by_cases a : 2^t ≤ x
    · by_cases b : x < 2^t*2
      · rw [eq a b]
        simp [a,b,Nat.not_lt_of_ge a,show x-2^t < 2^t by omega]
      simp [b,Nat.not_lt_of_ge a,show ¬x-2^t < 2^t by omega]
    simp [a,show x < 2^t by omega,show x < 2^t*2 by omega]

theorem big_bit (small : w < 32768) : big.testBit w = true := by
  simp only [big,Nat.shiftLeft_eq,Nat.one_mul,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  exact small


def Encodes (L : Graph I) (d w : Nat) : Prop :=
  ∀ i j, (entry d i j).testBit w = true ↔ L.adj i j

structure Valid (L : Graph I) (p : Nat) : Prop where
  tri : ∀ i j k, Tri L i j k →
    ¬ (picked p i j = picked p j k ∧ picked p j k = picked p k i)
  arc : ∀ i j, L.adj i j → picked p i j = false →
    L.adj i (head p i) → L.adj j (head p j) →
    L.adj i (head p j) ∨ L.adj j (head p i)

private theorem hit {i j : I} (h : i < j) : (i,j) ∈ pairs := by simp [pairs,all,h]

theorem notfour (enc : Encodes L d w) (k4 : K4Free L) :
    (four d).testBit w = false := by
  rw [Bool.eq_false_iff]
  intro yes
  obtain ⟨⟨i,j,k,l⟩,_,ok⟩ := union_iff.mp yes
  simp only [Nat.testBit_and,Bool.and_eq_true,enc _ _] at ok
  exact k4 i j k l ok.1.1.1.1.1 ok.1.1.1.1.2 ok.1.1.1.2 ⟨ok.1.1.2,ok.2,L.symm ok.1.2⟩

private theorem ordertri (enc : Encodes L d w) (t : Tri L i j k)
    (pass : (mono d p).testBit w = false) (a : i < j) (b : j < k)
    (same : picked p i j = picked p j k ∧ picked p j k = picked p i k) : False := by
  apply Bool.false_ne_true
  refine Eq.trans pass.symm ?_
  refine union_iff.mpr ⟨(i,j,k),by simp [triples,all];exact ⟨i,j,hit a,k,b,rfl,rfl,rfl⟩,?_⟩
  simp only [same.1,same.2,beq_self_eq_true,Bool.and_self,if_true,Nat.testBit_and,
    Bool.and_eq_true,enc _ _]
  exact ⟨⟨t.1,L.symm t.2.2⟩,t.2.1⟩

private theorem symmetric (p : Nat) (i j : I) : picked p i j = picked p j i := by
  simp only [picked,Bool.or_comm]

private theorem clean (enc : Encodes L d w) (pass : (mono d p).testBit w = false)
    (i j k : I) (t : Tri L i j k)
    (same : picked p i j = picked p j k ∧ picked p j k = picked p k i) : False := by
  have ne {a b} (e : L.adj a b) : a.val ≠ b.val :=
    fun h => L.loopless _ (Fin.ext h ▸ e)
  have ij := ne t.1
  have jk := ne t.2.1
  have ki := ne t.2.2
  have back : Tri L k j i := ⟨L.symm t.2.1,L.symm t.1,L.symm t.2.2⟩
  have ij' := symmetric p i j
  have jk' := symmetric p j k
  have ki' := symmetric p k i
  have rank : (i < j ∧ j < k) ∨ (j < k ∧ k < i) ∨ (k < i ∧ i < j) ∨
      (k < j ∧ j < i) ∨ (j < i ∧ i < k) ∨ (i < k ∧ k < j) := by simp only [Fin.lt_def];omega
  rcases rank with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩
  · exact ordertri enc t pass a b (by grind)
  · exact ordertri enc t.rotate pass a b (by grind)
  · exact ordertri enc t.rotate.rotate pass a b (by grind)
  · exact ordertri enc back pass a b (by grind)
  · exact ordertri enc back.rotate pass a b (by grind)
  exact ordertri enc back.rotate.rotate pass a b (by grind)


private theorem orderarc (enc : Encodes L d w) (small : w < 32768)
    (pass : (clash d p).testBit w = false) (a : i < j) (e : L.adj i j)
    (b : picked p i j = false) (u : L.adj i (head p i)) (v : L.adj j (head p j)) :
    L.adj i (head p j) ∨ L.adj j (head p i) := by
  apply Classical.byContradiction
  intro none
  have ni : head p i ≠ i := fun t => L.loopless _ (t ▸ u)
  have nj : head p j ≠ j := fun t => L.loopless _ (t ▸ v)
  have x : (entry d i (head p j)).testBit w = false :=
    Bool.eq_false_iff.mpr (fun h => none (.inl ((enc _ _).mp h)))
  have y : (entry d j (head p i)).testBit w = false :=
    Bool.eq_false_iff.mpr (fun h => none (.inr ((enc _ _).mp h)))
  apply Bool.false_ne_true
  refine pass.symm.trans (union_iff.mpr ⟨(i,j),hit a,?_⟩)
  simp [b,ni,nj,Nat.testBit_and,Nat.testBit_or,Nat.testBit_xor,x,y,big_bit small,enc _ _,e,u,v]

theorem accept (enc : Encodes L d w) (small : w < 32768)
    (hp : (true ^^ ((mono d p).testBit w || (clash d p).testBit w)) = true) :
    Valid L p := by
    have m : (mono d p).testBit w = false := by
      cases h : (mono d p).testBit w <;> simp_all
    have c : (clash d p).testBit w = false := by
      cases h : (clash d p).testBit w <;> simp_all
    refine ⟨clean enc m,?_⟩
    intro i j e b u v
    have ne : i ≠ j := fun t => L.loopless _ (t ▸ e)
    rcases Fin.lt_or_lt_of_ne ne with a|a
    · exact orderarc enc small c a e b u v
    exact (orderarc enc small c a (L.symm e) ((symmetric ..).trans b) v u).symm

theorem checked {ps : List Nat} {target : I} (enc : Encodes L d w) (k4 : K4Free L)
    (small : w < 32768) (ok : check d target ps = true) :
    ∃ p, head p 0 = target ∧ Valid L p := by
  have r := big_bit small
  rw [show big = _ from beq_iff_eq.mp ok,Nat.testBit_or,notfour enc k4,Bool.false_or] at r
  obtain ⟨p,_,hp⟩ := union_iff.mp r
  split at hp
  · rename_i pt
    simp only [Nat.testBit_xor,big_bit small,Nat.testBit_or] at hp
    exact ⟨p,beq_iff_eq.mp pt,accept enc small hp⟩
  simp at hp
end Erdos151.Order67.Master.Heads
