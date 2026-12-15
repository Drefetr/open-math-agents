import Order67G11TideWin

/-! A single deletion rule valid on a whole cell. For a slope rule,
the only interior change of slope occurs at the cap on heavy vertices. -/
namespace Erdos151.Order67.G11Core.Tide

structure Choice where
  r : Nat
  a : Nat
  b : Nat
  m : Nat
  h : Nat
  deriving Inhabited

def Choice.count (w : Choice) (p : Cell) :=
  dynamicCount w.r p.t (min p.T (min p.U p.E)) p.E

def Choice.atExcess (w : Choice) (p : Cell) (e : Nat) : Bool :=
  decide (w.a*p.D + 25*p.t + min p.T (min p.U e)*(w.m-w.h) < p.t*w.m + w.b*e)

def Choice.test (w : Choice) (p : Cell) : Bool :=
  if w.r = 0 then
    decide (25 ≤ w.m) && w.atExcess p p.l && w.atExcess p p.E &&
      w.atExcess p (min p.E (max p.l (min p.T p.U)))
  else decide (w.r ≤ 2 ∧ 0 < w.count p)

def Choice.need (w : Choice) (p : Cell) (q y : Nat) : Bool :=
  if w.r = 0 then decide (w.a*y + 25 < (if q = 0 then w.m else w.h) + w.b*q)
  else if w.a = 0 then decide (q = 0 ∧ y ≤ p.D / w.count p)
  else decide (y - q ≤ (p.D - p.l) / w.count p)

private theorem swap_mul {a b x y : Nat} (hab : a ≤ b) (hxy : x ≤ y) :
    a*y + b*x ≤ a*x + b*y := by
  have up := Nat.mul_le_mul_right (y-x) hab
  have eq (n : Nat) : n*(y-x) + n*x = n*y := by rw [← Nat.mul_add,Nat.sub_add_cancel hxy]
  have := eq a
  have := eq b
  omega

private theorem interpolate {A B k g b l E e : Nat}
    (lo : A + min k l*g < B + b*l)
    (hi : A + min k E*g < B + b*E)
    (mid : A + min k (min E (max l k))*g < B + b*min E (max l k))
    (hl : l ≤ e) (hE : e ≤ E) :
    A + min k e*g < B + b*e := by
  by_cases right : k ≤ e
  · rw [show min k e = k by omega]
    rw [show min k (min E (max l k)) = k by omega] at mid
    have := Nat.mul_le_mul_left b (show min E (max l k) ≤ e by omega)
    omega
  rw [show min k e = e by omega,Nat.mul_comm e g]
  by_cases rise : g ≤ b
  · rw [show min k l = l by omega,Nat.mul_comm l g] at lo
    have := swap_mul rise hl
    omega
  have shift (z : Nat) (hz : e ≤ z) (ok : A + z*g < B + b*z) : A + g*e < B + b*e := by
    rw [Nat.mul_comm z g] at ok
    have := swap_mul (show b ≤ g by omega) hz
    omega
  by_cases last : E ≤ k
  · apply shift E hE
    rwa [show min k E = E by omega] at hi
  apply shift k (by omega)
  rw [show min E (max l k) = k by omega,show min k k = k by omega] at mid
  exact mid

private theorem slope_hit {w : Choice} {p : Cell} {u t e d : Nat}
    (test : w.test p = true) (zero : w.r = 0)
    (hu : u ≤ p.U) (ht : p.t ≤ t) (hT : t ≤ p.T)
    (hl : p.l ≤ e) (hE : e ≤ p.E) (hD : d ≤ p.D) :
    let U := min t (min u e)
    w.a*d + 25*t < (t-U)*w.m + U*min w.m w.h + w.b*e := by
  intro U
  simp only [Choice.test,zero,if_true,Bool.and_eq_true,Choice.atExcess,decide_eq_true_eq] at test
  obtain ⟨⟨⟨hm,lo⟩,hi⟩,mid⟩ := test
  have re (x : Nat) : min p.T (min p.U x) = min (min p.T p.U) x := by omega
  rw [re] at lo hi mid
  have pay := interpolate lo hi mid hl hE
  have cost := Nat.mul_le_mul_left w.a hD
  have nr := swap_mul hm ht
  rw [Nat.mul_comm w.m p.t,Nat.mul_comm w.m t] at nr
  have gap := Nat.mul_le_mul_right (w.m-w.h) (show U ≤ min (min p.T p.U) e by unfold U; omega)
  have one : U*(w.m-w.h) + U*min w.m w.h = U*w.m := by
    rw [← Nat.mul_add,show w.m-w.h + min w.m w.h = w.m by omega]
  have two : (t-U)*w.m + U*w.m = t*w.m := by
    rw [← Nat.add_mul,Nat.sub_add_cancel (show U ≤ t by unfold U; omega)]
  omega

private theorem count_le {w : Choice} {p : Cell} {u t e : Nat}
    (hu : u ≤ p.U) (ht : p.t ≤ t) (hT : t ≤ p.T) (hE : e ≤ p.E) :
    w.count p ≤ dynamicCount w.r t (min t (min u e)) e := by
  unfold Choice.count dynamicCount
  dsimp only
  by_cases z : w.r = 0
  · simp only [z,if_true]; exact ht
  by_cases o : w.r = 1
  · simp only [if_neg z,if_pos o]; omega
  simp only [if_neg z,if_neg o]
  omega

theorem paid_of_choice {w : Choice} {p : Cell} (test : w.test p = true)
    (next : ∀ q y, q ≤ y → y ≤ 5 → w.need p q y = true → Step p q y w.r) :
    Paid p := by
  intro u t e d v hu ht hT hl hE hD hv ok
  apply win_of_rule
  by_cases z : w.r = 0
  · left
    refine ⟨w.a,w.b,w.m,w.h,25,?_,slope_hit test z hu ht hT hl hE hD⟩
    intro q y qy y5 bad
    apply Nat.le_of_not_gt
    intro need
    have s := next q y qy y5 (by rw [Choice.need,if_pos z]; exact decide_eq_true need)
    rw [z] at s
    exact bad (s.admissible qy y5 hu ht hT hl hE hD hv ok)
  right
  rw [Choice.test,if_neg z] at test
  obtain ⟨hr,hk⟩ := of_decide_eq_true test
  by_cases plain : w.a = 0
  · left
    refine ⟨w.r,w.count p,hr,hk,count_le hu ht hT hE,?_⟩
    intro y y5 le
    have need : w.need p 0 y = true := by
      rw [Choice.need,if_neg z,if_pos plain]
      exact decide_eq_true ⟨rfl,Nat.le_trans le (Nat.div_le_div_right hD)⟩
    exact (next 0 y (Nat.zero_le _) y5 need).admissible (Nat.zero_le _) y5 hu ht hT hl hE hD hv ok
  · right
    refine ⟨w.r,w.count p,hr,hk,count_le hu ht hT hE,?_⟩
    intro q y qy y5 le
    have need : w.need p q y = true := by
      rw [Choice.need,if_neg z,if_neg plain]
      exact decide_eq_true (Nat.le_trans le (Nat.div_le_div_right
        (show d-e ≤ p.D-p.l by omega)))
    exact (next q y qy y5 need).admissible qy y5 hu ht hT hl hE hD hv ok

#print axioms paid_of_choice
end Erdos151.Order67.G11Core.Tide
