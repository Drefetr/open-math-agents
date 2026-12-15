import Order67G11PoolScan
import Order67G11PoolChoice

/-! Each interval of the arithmetic scan uses a lower bound on the
number of candidates and the energy, together with an upper bound on
the shortfall. This proves the test for each covered lattice point. -/
namespace Erdos151.Order67.G11Core.PoolScan
open Finset

def Cases (W T E u δ : Nat) : Prop :=
  23479 ≤ 18*W+15*T+20*u+10*δ ∨
  10545 ≤ 8*W+4*T+10*E+12*u+3*δ ∨
  13639 ≤ 10*W+18*T+E+16*u+6*δ ∨
  14902 ≤ 10*W+12*T+16*E+85*u+11*δ

structure Constraints (W t E u δ i j : Nat) (short : Bool) : Prop where
  ue : u ≤ E
  eu : E ≤ 5*u
  ed : E ≤ δ
  pop : t ≤ 46
  count : size i j ≤ t
  lower : minT i j short ≤ t+E
  upper : t+E ≤ capT j short
  firstRate : 98+76*(i-1) ≤ 4*(t+E)+5*E
  nextRate : 108+87*(j-1)+E ≤ 5*(t+E)
  firstCost : weight i 0 (t+E) t u E E δ ≤ W
  nextCost : weight j 2 (t+E) t u E E δ ≤ W

def Inside (a : Box) (j E u δ : Nat) : Prop :=
  a.x ≤ u ∧ u ≤ a.y ∧ (j = 0 ∨ a.y ≤ 17) ∧ a.e ≤ E ∧ E ≤ a.f ∧ a.d ≤ δ ∧ δ ≤ a.r

variable {W t E u δ i j : Nat} {short : Bool} {a : Box}

private theorem inside_split (h : Inside a j E u δ) :
    Inside (splitBox a).1 j E u δ ∨ Inside (splitBox a).2 j E u δ := by
  unfold Inside at *
  unfold splitBox
  dsimp only
  split_ifs <;> dsimp only <;> omega

private theorem price_le {r F s v l h d p : Nat}
    (ht : 20 ≤ s) (hs : s ≤ t) (hF : t+E ≤ F) (hv : u ≤ v)
    (pos : r = 0 ∨ v ≤ 17) (hl : l ≤ E) (hh : E ≤ h) (hd : δ ≤ d) :
    poolPrice (poolCount (currentRule r F 20 j p) (currentSize r s 20 j p) v h) d l p ≤
      poolPrice (poolCount (currentRule r (t+E) 20 j p) (currentSize r t 20 j p) u E) δ E p := by
  have low : 20 ≤ currentSize r s 20 j p := by unfold currentSize; split <;> omega
  have order : currentSize r s 20 j p ≤ currentSize r t 20 j p := by
    unfold currentSize
    split <;> omega
  refine poolPrice_mono (poolCount_pos (by decide : 0 < 20) low ?_) ?_ hd hl
  · unfold currentRule
    split <;> omega
  · apply (poolCount_mono order).trans
    unfold poolCount currentRule
    split_ifs <;> omega

private theorem weight_le {r F s v l h d : Nat}
    (ht : 20 ≤ s) (hs : s ≤ t) (hF : t+E ≤ F) (hv : u ≤ v)
    (pos : j = 0 ∨ r = 0 ∨ v ≤ 17) (hl : l ≤ E) (hh : E ≤ h) (hd : δ ≤ d) :
    weight j r F s v l h d ≤ weight j r (t+E) t u E E δ := by
  apply Nat.add_le_add_left
  rcases pos with rfl|ok
  · exact le_rfl
  have induction_step (k : Nat) : paid j r F s v l h d k ≤ paid j r (t+E) t u E E δ k := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [paid,paid]
      exact Nat.add_le_add ih (price_le ht hs hF hv ok hl hh hd)
  exact induction_step j

private theorem passes_sound (c : Constraints W t E u δ i j short)
    (h : Inside a j E u δ) (ok : passes i j short a = true) : Cases W (t+E) E u δ := by
  obtain ⟨ax,ay,side,ae,af,ad,ar⟩ := h
  have lo : low i j short a ≤ E := by
    have := c.lower
    have := c.ue
    have := c.pop
    unfold low
    omega
  have hi : E ≤ high i j short a := by
    have := c.upper
    have := c.eu
    have := c.ed
    have := c.count
    unfold high
    omega
  have en : energy i j short a ≤ t+E := by
    have h1 := c.lower
    have h2 := c.count
    have h3 := c.firstRate
    have h4 := c.nextRate
    simp only [energy]
    omega
  let n := max (size i j) (energy i j short a - high i j short a)
  have card : 20 ≤ n := by
    exact le_trans (show 20 ≤ size i j from Nat.le_add_right _ _) (le_max_left _ _)
  have small : n ≤ t := by
    unfold n
    have := c.count
    omega
  have price : max (weight i 0 (capT j short) n a.y (low i j short a) (high i j short a) a.r)
      (weight j 2 (capT j short) n a.y (low i j short a) (high i j short a) a.r) ≤ W :=
    max_le ((weight_le card small c.upper ay (.inr (.inl rfl)) lo hi ar).trans c.firstCost)
      ((weight_le card small c.upper ay (by omega) lo hi ar).trans c.nextCost)
  have hd : max a.d (low i j short a) ≤ δ := max_le ad (lo.trans c.ed)
  have p := c.pop
  have e := c.upper
  simp only [passes,test,Bool.or_eq_true,decide_eq_true_eq] at ok
  unfold n at small price
  unfold Cases
  omega

theorem check_sound (c : Constraints W t E u δ i j short)
    (n : Nat) (h : Inside a j E u δ) (ok : check i j short n a = true) :
    Cases W (t+E) E u δ := by
  induction n generalizing a with
  | zero => simp [check] at ok
  | succ n ih =>
    rw [check] at ok
    split at ok
    · exact passes_sound c h (by assumption)
    · rw [Bool.and_eq_true] at ok
      rcases inside_split h with left | right
      · exact ih left ok.1
      · exact ih right ok.2

#print axioms check_sound
end Erdos151.Order67.G11Core.PoolScan
