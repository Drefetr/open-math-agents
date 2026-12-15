import Order67G11RemovalScan
import Order67G11RemovalStep

/-! Combine the costs of the universal and eligible deletions.
The computed scan only uses monotone lower estimates on boxes,
so its verification applies to every graph satisfying the two paths. -/
namespace Erdos151.Order67.G11Core
open Finset G11
namespace RemovalScan

def Cases (W T E g δ : Nat) : Prop :=
  38608 ≤ 30*W+21*T+3*g+20*δ ∨
  18896 ≤ 14*W+16*T+16*E+4*g+7*δ ∨
  27023 ≤ 18*W+75*T+4*g+17*δ

structure Constraints (W T E g δ i j : Nat) : Prop where
  g9 : 9 ≤ g
  ge : g ≤ 9*E
  ed : E ≤ δ
  te : T ≤ 47+E
  cap : T ≤ 77
  ti : 20+(i-1)+E ≤ T
  tj : 20+3*(j-1)+E ≤ T
  ri : 22+9*(i-1) ≤ T
  rj : 22+19*(j-1) ≤ T
  ui : 98+76*(i-1) ≤ 4*T+5*E
  uj : 108+87*(j-1) ≤ 5*T-E
  wi : weight i 20 δ E ≤ W
  wj : weight j (20-g/7) δ E ≤ W

def Inside (a : Box) (E g δ : Nat) : Prop :=
  a.x ≤ g/7 ∧ g/7 ≤ a.y ∧ a.y ≤ 19 ∧ a.e ≤ E ∧ E ≤ a.f ∧ a.d ≤ δ ∧ δ ≤ a.r

variable {W T E g δ i j : Nat} {a : Box}

private theorem inside_split (h : Inside a E g δ) :
    Inside (splitBox a).1 E g δ ∨ Inside (splitBox a).2 E g δ := by
  unfold Inside at *
  unfold splitBox
  dsimp only
  split_ifs <;> dsimp only <;> omega

private theorem weight_le {k l d e : Nat} (pos : 0 < k) (kl : k ≤ l)
    (hd : δ ≤ d) (he : e ≤ E) (i : Nat) :
    weight i k d e ≤ weight i l δ E := by
  apply Nat.add_le_add_left
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    simp only [paid]
    apply Nat.add_le_add ih
    unfold step
    apply Nat.sub_le_sub_left
    apply min_le_min le_rfl
    apply min_le_min
    · apply Nat.mul_le_mul_left
      exact (Nat.div_le_div_right (show δ + 5*i ≤ d + 5*i by omega)).trans
        (Nat.div_le_div_left kl pos)
    · apply Nat.mul_le_mul_left
      exact (Nat.div_le_div_right (show 2*δ-E+18*i ≤ 2*d-e+18*i by omega)).trans
        (Nat.div_le_div_left kl pos)

private theorem passes_sound (c : Constraints W T E g δ i j)
    (h : Inside a E g δ) (ok : passes i j a = true) : Cases W T E g δ := by
  obtain ⟨hx,hy,hy19,he,hf,hd,hr⟩ := h
  have m : mass a ≤ g := max_le c.g9 (by omega)
  have t : minimumT i j ≤ T := max_le c.ri c.rj
  have s : size i j + E ≤ T := by
    have := c.ti
    have := c.tj
    unfold size
    omega
  have u : low i j a ≤ E :=
    max_le he (max_le (by have := c.ge; omega) (by have := c.te; omega))
  have v : E ≤ high i j a :=
    le_min hf (le_min (c.ed.trans hr) (by have := c.cap; omega))
  have q : energy i j a ≤ T := by
    exact max_le (max_le (by omega) t)
      (max_le (by have := c.ui; omega) (by have := c.uj; omega))
  have b : max a.d (low i j a) ≤ δ := max_le hd (u.trans c.ed)
  have w : max (weight i 20 a.r (low i j a))
      (weight j (20-a.y) a.r (low i j a)) ≤ W := by
    exact max_le ((weight_le (by decide) (le_refl 20) hr u i).trans c.wi)
      ((weight_le (by omega) (by omega) hr u j).trans c.wj)
  have cap := c.cap
  simp only [passes,test,Bool.or_eq_true,decide_eq_true_eq] at ok
  unfold Cases
  omega

private theorem check_sound (c : Constraints W T E g δ i j)
    (n : Nat) (h : Inside a E g δ) (ok : check i j n a = true) :
    Cases W T E g δ := by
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

private theorem lookup {i t : Nat} (hi : 1 ≤ i) (hi' : i ≤ 7)
    (row : (liftedTriangleRow 13)[67-i]? = some t) : triangle i = t := by
  have eq : (liftedTriangleRow 13)[67-i]? = some (triangle i) := by
    interval_cases i <;> decide +kernel
  exact Option.some.inj (eq.symm.trans row)

private theorem paid_eq (k d e j : Nat) :
    paid k d e j = ∑ i ∈ range j, removalPrice k d e i := by
  induction j with
  | zero => simp [paid]
  | succ i ih =>
    rw [paid,ih,sum_range_succ]
    rfl

private theorem ninety (c : Constraints W T E g δ i j)
    (hj : 1 ≤ j) (hj' : j ≤ 3) (big : 91 ≤ δ) : Cases W T E g δ := by
  have pay (u : Nat) : 16*u ≤ paid (20-g/7) δ E u := by
    induction u with
    | zero => simp
    | succ u ih =>
      rw [paid]
      unfold step
      omega
  have w := c.wj
  unfold weight at w
  have z := pay j
  have g9 := c.g9
  have t := c.rj
  left
  interval_cases j <;> simp only [triangle] at w <;> omega

private theorem covered (hi : 1 ≤ i) (hi' : i ≤ 7) (hj : 1 ≤ j) (hj' : j ≤ 3) :
    check i j 21 first = true := by
  have h := List.all_eq_true.mp verified (i-1) (List.mem_range.mpr (by omega))
  have v := List.all_eq_true.mp h (j-1) (List.mem_range.mpr (by omega))
  rwa [Nat.sub_add_cancel hi, Nat.sub_add_cancel hj] at v

end RemovalScan
open RemovalScan

theorem removal_bound {W T E g δ : Nat} (hg : 9 ≤ g) (gm : g ≤ 9*E)
    (ed : E ≤ δ) (he : 2 ≤ E) (tea : T ≤ 47 + E)
    (all : ∃ i t : Nat, 1 ≤ i ∧ 20+(i-1)*1+E ≤ T ∧ 20+2+(i-1)*9 ≤ T ∧
      98+(i-1)*76 ≤ 4*T+5*E ∧ (liftedTriangleRow 13)[67-i]? = some t ∧
      4*t + ∑ k ∈ range i, removalPrice 20 δ E k ≤ W)
    (sel : g < 140 → ∃ j t : Nat, 1 ≤ j ∧ 20+(j-1)*3+E ≤ T ∧ 20+2+(j-1)*19 ≤ T ∧
      108+(j-1)*87 ≤ 5*T-E ∧ (liftedTriangleRow 13)[67-j]? = some t ∧
      4*t + ∑ k ∈ range j, removalPrice (20-g/7) δ E k ≤ W) :
    38608 ≤ 30*W+21*T+3*g+20*δ ∨
    18896 ≤ 14*W+16*T+16*E+4*g+7*δ ∨
    27023 ≤ 18*W+75*T+4*g+17*δ ∨ 140 ≤ g ∨ 78 ≤ T := by
  by_cases g0 : 140 ≤ g
  · exact .inr (.inr (.inr (.inl g0)))
  by_cases t0 : 78 ≤ T
  · exact .inr (.inr (.inr (.inr t0)))
  obtain ⟨i,a,hi,ti,ri,ui,ai,wi⟩ := all
  obtain ⟨j,b,hj,tj,rj,uj,bj,wj⟩ := sel (by omega)
  have li : i ≤ 7 := by omega
  have lj : j ≤ 3 := by omega
  have c : Constraints W T E g δ i j := by
    refine ⟨hg,gm,ed,tea,by omega,by omega,by omega,by omega,by omega,by omega,by omega,?_,?_⟩
    · rwa [weight,lookup hi li ai,paid_eq]
    · rwa [weight,lookup hj (by omega) bj,paid_eq]
  have solved : Cases W T E g δ := by
    by_cases h : 91 ≤ δ
    · exact ninety c hj lj h
    exact check_sound c 21 (a:=first) (by unfold Inside first; dsimp only; omega)
      (covered hi li hj lj)
  rcases solved with a | b | d
  · exact .inl a
  · exact .inr (.inl b)
  · exact .inr (.inr (.inl d))

#print axioms removal_bound
end Erdos151.Order67.G11Core
