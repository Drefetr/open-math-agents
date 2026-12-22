import Order67G11CoreSizeTenBits

/-! Every relabelling leaf supplies a surjection and a strict increase of
the binary upper triangle. -/
namespace Erdos151.Order67.G11Core.Ten
open Finset SimpleGraph
open scoped Classical

def ix (i j : V) := 10*i.val+j.val

private theorem ix_eq {i j u v : V} (e : ix i j = ix u v) : i=u ∧ j=v := by
  unfold ix at e
  have h : i = u := Fin.ext (by omega)
  exact ⟨h, Fin.ext (by omega)⟩

private theorem shuffled {x w : Nat} {i j : V} (h : pair (shuffle x w) i j = true) :
    pair x (src w i) (src w j) = true := by
  simp only [shuffle,pair,at_gather,Nat.testBit_shiftLeft,Nat.testBit_and,
    Nat.testBit_shiftRight,Bool.and_eq_true,decide_eq_true_eq,at_row,ones,
    Nat.testBit_two_pow_sub_one] at h
  obtain ⟨a,ha,⟨b,hb,u,v⟩,c,hc⟩ := h
  have eq := ix_eq (i:=i) (j:=j) (u:=c) (v:=a) (by unfold ix; omega)
  obtain ⟨rfl,rfl⟩ := eq
  have t : i = b := Fin.ext (by omega)
  subst b
  unfold pair
  convert u using 1
  congr 1
  omega

private theorem upper_ix {q : Nat} (h : upper.testBit q = true) : ∃ i j, q = ix i j := by
  simp only [upper,at_gather,Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,ones,
    Nat.testBit_xor,Nat.testBit_two_pow_sub_one] at h
  obtain ⟨i,h,t⟩ := h
  have small : q - 10*i.val < 10 := by
    by_contra! e
    simp [show ¬ q - 10*i.val < 10 by omega,show ¬ q - 10*i.val < i.val+1 by omega] at t
  exact ⟨i,⟨_,small⟩,by simp [ix]; omega⟩

noncomputable def weight (A : SimpleGraph V) : Nat :=
  upper &&& gather (fun i => gather (fun j => if A.Adj i j then 2^(ix i j) else 0))

private theorem weight_bit {A : SimpleGraph V} {i j : V} :
    (weight A).testBit (ix i j) = true ↔ upper.testBit (ix i j) = true ∧ A.Adj i j := by
  simp only [weight,Nat.testBit_and,Bool.and_eq_true,at_gather]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨a,b,h⟩
    split at h
    · obtain ⟨rfl,rfl⟩ := ix_eq (of_decide_eq_true (by rwa [Nat.testBit_two_pow] at h) :
        ix a b = ix i j)
      assumption
    · simp at h
  · exact fun h => ⟨i,j,by simp [h]⟩

def Maximal (A : SimpleGraph V) : Prop :=
  ∀ f : V → V, Function.Surjective f → A.Adj (f 9) (f 8) → A.Adj (f 9) (f 7) →
    A.Adj (f 8) (f 7) → weight (A.comap f) ≤ weight A

theorem not_greater {A : SimpleGraph V} {yes no w : Nat} (best : Maximal A)
    (posY : Records yes A.Adj) (neg : Records no (fun i j => ¬ A.Adj i j))
    (ok : greater yes no w = true) : False := by
  simp only [greater,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨hit,a⟩,b⟩,c⟩,lt⟩ := ok
  have surj : Function.Surjective (src w) := by
    intro i
    have h := at_fill hit i.isLt
    simp only [at_gather,Nat.testBit_two_pow,decide_eq_true_eq] at h
    obtain ⟨j,h⟩ := h
    exact ⟨j,Fin.ext h⟩
  have pos' {i j} (h : pair (shuffle yes w) i j = true) : A.Adj (src w i) (src w j) :=
    posY.pair_at (shuffled h)
  have up := best (src w) surj (pos' a) (pos' b) (pos' c)
  apply lt.not_ge
  refine le_trans ?_ (up.trans ?_)
  · apply Nat.le_of_testBit
    intro q h
    rw [Nat.testBit_and,Bool.and_eq_true] at h
    obtain ⟨i,j,rfl⟩ := upper_ix h.2
    exact weight_bit.mpr ⟨h.2,pos' (i:=i) (j:=j) h.1⟩
  · apply Nat.le_of_testBit
    intro q h
    have hq : upper.testBit q = true := by
      unfold weight at h
      rw [Nat.testBit_and,Bool.and_eq_true] at h
      exact h.1
    obtain ⟨i,j,rfl⟩ := upper_ix hq
    have miss : no.testBit (ix i j) = false :=
      Bool.eq_false_iff.mpr fun p => neg.pair_at (i:=i) (j:=j) p (weight_bit.mp h).2
    simp [Nat.testBit_xor,Nat.testBit_and,hq,miss]

#print axioms not_greater
end Erdos151.Order67.G11Core.Ten
