import Std

namespace Order67Rank22

/-- The 45-high incidence estimate. The left side uses the private-group
tables and the right side bounds the walks and the corrected coverage. -/
theorem excess_cap (a b f m : Nat)
    (n : a+b+f=22) (deg : 8*a+9*b+10*f=2*m)
    (coverage : 59*a+71*b+80*f ≤ 40*a+36*b+30*f+7*(5*a+4*b+3*f)+180) :
    b+2*f ≤ 22 := by omega

/-- Sum the order-22 degree-nine residual identity. The inputs t8,t9 are
sums of link edge counts. c counts edges between the two degree classes.
The rank input is the incident triangle count applied to all vertices. -/
theorem rank_sum (a b m c t8 t9 e : Nat)
    (n : a + b = 22) (deg : 8*a+9*b=2*m)
    (rank : 3*m ≤ t8+t9) (links : t8 ≤ 8*a+c)
    (residual : 2*e+18*b=32*b+b*b+2*t9+2*c) :
    33*b+b*b+176 ≤ 2*e := by omega

/-- If the largest degree-nine residual has at most 30 edges then
the number of degree-nine vertices lies between 12 and 16. -/
theorem max_residual (b e : Nat) (lo : 8 ≤ b) (hi : b ≤ 22)
    (even : b%2=0) (total : 33*b+b*b+176 ≤ 2*e)
    (small : e ≤ 30*b) : 29*b < e ∧ 12 ≤ b ∧ b ≤ 16 := by
  have cases : b = 8 ∨ b = 10 ∨ b = 12 ∨ b = 14 ∨ b = 16 ∨
      b = 18 ∨ b = 20 ∨ b = 22 := by omega
  rcases cases with h|h|h|h|h|h|h|h <;> subst b <;> omega

/-- A 5-regular extremal residual cannot consist entirely of nines. -/
theorem regular (b s t : Nat) (bnd : b ≤ 16) (minLink : 10 ≤ t)
    (identity : 60+2*s=32+b+2*t)
    (allNine : b=1+s+12) : False := by omega

/-- Every one of the twelve residual vertices has an external degree of
at least two if the pivot neighbourhood has no triangle-free enlargement. -/
theorem residual_cap (d c : Nat) (deg : d+c ≤ 9) (outside : 2 ≤ c) :
    d ≤ 7 := by omega

/-- q is the corrected contact count, j the selected singles, r the
    number of anchors with five marked singles and P the private total.
    The alternatives use the order-eight through order-five tables. -/
theorem ten_walk (q j r P w s : Nat)
    (contacts : 2 * (q + j) ≤ w + P + s) (seen : q + j ≤ w)
    (singles : s ≤ 2*j + r) (low : 37 ≤ q)
    (p8 : q = 37 → P + 3*r ≤ 31) (p7 : q = 38 → P + 3*r ≤ 32)
    (p6 : q = 39 → P + 3*r ≤ 34) (p5 : q = 40 → P + 3*r ≤ 39) :
    41 ≤ w := by omega

/-- Ten neighbours have at most fifty high contacts before subtracting
    their core excess. -/
theorem ten_weight (w s : Nat) (walks : 41 ≤ w) (budget : w + s ≤ 50) :
    s ≤ 9 := by omega

/-- The pivot link threshold used to skip impossible link matrices. -/
theorem link_threshold (b e s t : Nat) (partition : b ≤ 13+s)
    (identity : 2*e+2*s=32+b+2*t) : e ≤ 22+t := by omega

/-- The degree-five branch after the finite checks have forced all
    twelve residual vertices to be nines. -/
theorem no_regular (b e s t : Nat) (lo : 8 ≤ b) (hi : b ≤ 22)
    (even : b%2=0) (total : 33*b+b*b+176 ≤ 2*e)
    (small : e ≤ 30*b) (minLink : 10 ≤ t)
    (identity : 60+2*s=32+b+2*t) (allNine : b=1+s+12) : False :=
  regular b s t (max_residual b e lo hi even total small).2.2 minLink identity allNine

#print axioms ten_walk
#print axioms no_regular
#print axioms rank_sum
#print axioms max_residual
end Order67Rank22
