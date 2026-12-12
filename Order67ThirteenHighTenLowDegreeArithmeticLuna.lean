import Mathlib

/-!
Draft arithmetic for the order-67, thirteen-high branch at independence ten.
These lemmas are conditional on bounds that the graph proof must establish.
For one high use b, c, ell, d, p with p the purity indicator. For a local
independent set let A, B, C, D be sums over its high anchors of
b-5, 7-c, 15-ell+p and 13-d+p, respectively. All quantities below are natural
numbers. In particular ell-p is never evaluated in Nat.
-/

namespace Erdos151.Order67.RankTenLowDegreeLuna

/-- Starting degree bounds before applying any of the four certificates. -/
def Initial (b c ell d p : ℕ) : Prop :=
  c ≤ 6 ∧ (b = 5 ∨ b + ell ≤ d + c) ∧ d ≤ 13 ∧
  (c = 6 → ell ≤ 6) ∧
  ((b = 5 ∧ c ≤ 5 ∧ ell ≤ 13) ∨ -- optional padded low, charged at grade five
   (b = 6 ∧ (4 ≤ c → ell ≤ c+5)) ∨
   (b = 7 ∧ (4 ≤ c → ell ≤ c+2)) ∨
   (b = 8 ∧ (3 ≤ c → ell ≤ c+2) ∧ (c = 5 → ell ≤ 5) ∧
    (c = 6 → 1 ≤ p)))

theorem first_row {b c ell d p : ℕ} (h : Initial b c ell d p) :
    6*b+c+2*ell ≤ 64+2*p := by
  unfold Initial at h
  omega

/-- All eight spokes in a ten. -/
theorem no_ten_eight {A B C t q : ℕ}
    (hRaw : 19 ≤ A) (hBare : B+q ≤ 13) (hOrd : C+q ≤ 62)
    (hRetain : 8 ≤ t+q) (hSum : 6*A+3*t ≤ B+2*C) : False := by
  omega

theorem eight_six_old_anchors {v w priv : ℕ}
    (hv : v ≤ 13) (hw : w ≤ 13)
    (hLo : 46 ≤ priv+v+w) (hHi : priv ≤ 22) :
    11 ≤ v ∧ 11 ≤ w := by omega

theorem second_row {b c ell d p : ℕ} (h : Initial b c ell d p)
    (h86 : b = 8 → c ≤ 5) (h85 : b = 8 → c = 5 → 1 ≤ p) :
    5*b+2*c+ell ≤ 54+p := by
  unfold Initial at h
  omega

theorem no_ten_seven {A B C q : ℕ}
    (hRaw : 18 ≤ A) (hBare : B+q ≤ 13) (hOrd : C+q ≤ 62)
    (hSum : 5*A ≤ 2*B+C) : False := by omega

theorem third_row {b c ell d p : ℕ} (h : Initial b c ell d p)
    (h86 : b = 8 → c ≤ 5) (h8 : b = 8 → d ≤ 10)
    (h84 : b = 8 → c = 4 → ell ≤ 4) (h7 : b = 7 → d ≤ 12) :
    3*b+ell ≤ 29+p := by
  unfold Initial at h
  omega

theorem no_local_nine_eight {A C t q : ℕ}
    (hRaw : 13 ≤ A) (hOrd : C+q ≤ 45)
    (hRetain : 8 ≤ t+q) (hSum : 3*A+t ≤ C) : False := by omega

theorem fourth_row {b c ell d p : ℕ} (h : Initial b c ell d p)
    (h86 : b = 8 → c ≤ 5)
    (h8 : b = 8 → d = 8 ∧ ell = c ∧ 1 ≤ p)
    (h7 : b = 7 → d ≤ 12) :
    6*b+c+2*ell ≤ 61+2*p ∧ 5*b+d ≤ 47+p := by
  unfold Initial at h
  omega

theorem no_ten_six {A B C t q : ℕ}
    (hRaw : 17 ≤ A) (hCap : A ≤ 3*t)
    (hBare : B+q ≤ 13) (hOrd : C+q ≤ 62)
    (hSum : 6*A+6*t ≤ B+2*C) : False := by omega

theorem no_local_nine_seven {A B C D t q : ℕ}
    (hRaw : 12 ≤ A) (hBare : B+q ≤ 19) (hOrd : C+q ≤ 45)
    (hDef : D ≤ 14) (hRetain : 7 ≤ t+q)
    (hSum : 6*A+6*t ≤ B+2*C) (hSumDef : 5*A ≤ 9*t+D) :
    False := by omega

theorem no_seven_five_maximum {A B t : ℕ}
    (hRaw : 13 ≤ A) (hCap : A ≤ 2*t)
    (hBare : B ≤ 13) (hLow : 2*t ≤ B) : False := by omega

#print axioms first_row
#print axioms no_ten_eight
#print axioms eight_six_old_anchors
#print axioms second_row
#print axioms no_ten_seven
#print axioms third_row
#print axioms no_local_nine_eight
#print axioms fourth_row
#print axioms no_ten_six
#print axioms no_local_nine_seven
#print axioms no_seven_five_maximum

end Erdos151.Order67.RankTenLowDegreeLuna
