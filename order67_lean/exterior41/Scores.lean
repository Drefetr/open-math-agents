import order67_lean.exterior41.Prescription

/-! Round 13 in ordered incidences. The exterior and the host high
count do not appear in the local matching or score argument. -/

namespace Erdos151.Order67.Exterior41
open Reduction

def A : Int := 7426554
def C : Int := 27834010

noncomputable def linkPairs (Q : Host) (x : V) := twice (cut Q (Q.adj x))
noncomputable def sixT (Q : Host) := total (linkPairs Q)

/-- Each triangle contributes both orientations of the opposite edge
at each of its three roots. This is T ≥ M, with no strictness needed. -/
def Rank (Q : Host) : Prop := 3 * twice Q ≤ sixT Q

/-- A price at threshold zero can have either sign. The function pay
is the cumulative sum of nonnegative prices at positive thresholds. -/
structure Offers where
  skew : V → V → Int
  pay : V → V → Nat → Int
  supply : V → V → Nat
  demand : V → V → Nat

def Reciprocal (Q : Host) (p : Offers) : Prop :=
  ∀ x y, Q.adj x y → p.demand x y ≤ p.supply y x ∧
    p.skew x y + p.skew y x = 0 ∧ ∀ i j, i ≤ j → p.pay x y i ≤ p.pay x y j

def price (p : Offers) (x y : V) :=
  p.skew x y + p.pay x y (p.supply x y) - p.pay y x (p.demand x y)

noncomputable def adjustment (Q : Host) (p : Offers) (x : V) :=
  neighbours Q (price p x) x

noncomputable def score (Q : Host) (p : Offers) (x : V) :=
  keep (support Q x) A + C * (linkPairs Q x - 3 * (degree Q x : Int)) + adjustment Q p x

variable {Q : Host} {p : Offers}

theorem reverse_price (ok : Reciprocal Q p) {x y} (e : Q.adj x y) :
    0 ≤ price p x y + price p y x := by
  obtain ⟨a,b,c⟩ := ok x y e
  obtain ⟨d,_,f⟩ := ok y x (Q.symm e)
  have := c _ _ d
  have := f _ _ a
  unfold price
  omega

theorem adjustment_nonneg (ok : Reciprocal Q p) : 0 ≤ total (adjustment Q p) := by
  let f := fun x y => keep (Q.adj x y) (price p x y)
  have tr := transpose f
  have h : total (fun _ => 0) ≤ total (fun x => total (f x) + total (fun y => f y x)) := by
    apply total_le
    intro x
    rw [← total_add]
    apply Int.le_trans (Int.le_of_eq total_zero.symm)
    apply total_le
    intro y
    by_cases e : Q.adj x y
    · simpa [f,keep,e,Q.symm e] using reverse_price ok e
    · have n : ¬ Q.adj y x := fun a => e (Q.symm a)
      simp [f,keep,e,n]
  rw [total_zero,total_add,← tr] at h
  change 0 ≤ total (fun x => total (f x))
  omega

theorem aggregate (ok : Reciprocal Q p) :
    A * (order Q : Int) + C * (sixT Q - 3 * twice Q) ≤ total (score Q p) := by
  unfold score
  rw [total_add,total_add,total_keep,total_mul,total_sub,total_mul,sum_degree,Int.mul_comm _ A]
  change A * (order Q : Int) + C * (sixT Q - 3 * twice Q) ≤
    A * (order Q : Int) + C * (sixT Q - 3 * twice Q) + total (adjustment Q p)
  exact Int.le_add_of_nonneg_right (adjustment_nonneg ok)

theorem aggregate_counts {M T : Int} (ok : Reciprocal Q p)
    (edges : twice Q = 2*M) (tri : sixT Q = 6*T) :
    7426554 * (order Q : Int) + 6*27834010*(T-M) ≤ total (score Q p) := by
  have h := aggregate ok
  rw [edges,tri] at h
  unfold A C at h
  omega

theorem zero_isolate {x : V} (h : ¬ support Q x) : score Q p x = 0 := by
  have no (y) : ¬ Q.adj x y := fun e => h ⟨y,e⟩
  have link : linkPairs Q x = 0 := by
    unfold linkPairs
    rw [← sum_degree]
    have nil (y) : degree (cut Q (Q.adj x)) y = 0 :=
      count_empty fun _ e => no y e.2.1
    simp [nil]
  simp [score,keep,h,link,isolated h,adjustment,neighbours,no]

/-- Each admitted triple consists of degree, ordered link size and the
net edge adjustment. It can be the image of any full token catalogue. -/
abbrev Catalogue := Nat → Int → Int → Prop

def Nonpositive (rows : Catalogue) : Prop :=
  ∀ d link payment, rows d link payment → A + C * (link - 3*(d : Int)) + payment ≤ 0

def Covers (rows : Catalogue) (Q : Host) : Prop :=
  ∃ p : Offers, Reciprocal Q p ∧ ∀ x, support Q x →
    rows (degree Q x) (linkPairs Q x) (adjustment Q p x)

theorem score_contradiction {rows : Catalogue} (positive : 0 < order Q)
    (rank : Rank Q) (cover : Covers rows Q) (check : Nonpositive rows) : False := by
  obtain ⟨p,ok,mem⟩ := cover
  have h : total (score Q p) ≤ total (fun _ => 0) := by
    apply total_le
    intro x
    by_cases hx : support Q x
    · simpa [score,keep,hx] using check _ _ _ (mem x hx)
    · exact Int.le_of_eq (zero_isolate hx)
  rw [total_zero] at h
  have bound := aggregate ok
  unfold A C at bound
  unfold Rank at rank
  omega

end Erdos151.Order67.Exterior41
