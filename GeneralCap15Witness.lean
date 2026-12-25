import GeneralWitnessOrder

/-!
# Witness floors for the direct cap-fifteen argument

At order 24 the linear density bound has one possible even exception.
The square bound rules it out. To establish order 24, apply the private
group estimates simultaneously at 72 exterior positions.
-/
namespace Erdos151.Witness16

open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open Order67.LowerDensity Order67.Lower33

theorem excess_fourteen {Q : Host} (k : K4Free Q) (m : Minimal Q) (lo : 24 ≤ order Q) :
    14 ≤ exc Q := by
  by_contra! low
  have even : exc Q = 2 * edges Q - 8 * (order Q : Int) := by
    unfold exc
    rw [twice_edges]
  have loc := slack_local k m (by omega)
  have pos := fun v => (loc v).1
  have cost := nonnegTotal pos
  have budget := slackBound m
  have tight := slackIdentity Q
  have rk := (rank_iff Q).mp (triangle_rank m)
  have eq : triangles Q = edges Q := by omega
  have deg (v) (_ : support Q v) : degree Q v ≤ 9 := by
    have := pointBound pos v
    have := (loc v).2.1
    omega
  have := square_bound k m deg eq
  omega

end Erdos151.Witness16

namespace Erdos151.GeneralLower

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

variable {n : ℕ} {G Q : SimpleGraph (Fin n)}

theorem minimal_excess_fourteen (h4 : Q.CliqueFree 4) (m : Minimal Q) (lo : 24 ≤ order Q) :
    14 ≤ exc Q := by
  by_contra! small
  have room := Relabel.room h4 m (by omega)
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q (by omega) (by omega)
  have size : 24 ≤ Order67.Exterior41.order (toOrderGraph R) := by
    rw [← GeneralLocal.order_eq_exterior_order_67,← l.order_eq]
    exact lo
  have high := Witness16.excess_fourteen (l.free h4) (minimal_iff_orderMinimal.mp (l.minimal m)) size
  rw [← GeneralLocal.exc_eq_lower33_exc_67,← l.exc_eq] at high
  omega

namespace Order27

open Erdos151.Order67 SafeDensity
noncomputable section

variable {A W Y : Finset (Fin n)} {h : ℕ} {p : Fin n → Finset (Fin n)}

def allowance7 (h b : ℕ) := if h ≤ 1 then h+1 else max 3 b

def credit7 (h : ℕ) (A : Finset (Fin n)) (p : Fin n → Finset (Fin n)) :=
  ∑ x ∈ A, allowance7 h (p x).card

/-- A fibre can have five unique marked contacts and two bare ones.
Two independent marked positions and credit three pay for all seven.
With room at most one, neither a second selected position nor a
third member of a private group is possible. -/
theorem exterior_family_seven (k : G.CliqueFree 4) (cap : graphCap G 15) (safe : Safe G A)
    (dis : Disjoint A Y) (room : A.card + h = 15) (few : ∀ x ∈ A, degIn G Y x ≤ 7) :
    ∃ W, Family G A W (group G A Y) h ∧
      Y.card ≤ clipped G A Y + W.card ∧
      2 * Y.card ≤ clipped G A Y + 2 * W.card + credit7 h A (group G A Y) := by
  choose f sub ind empty one two using fun x =>
    selection (x := x) (P := markedFibre G A Y x) k
      (fun _ h => (fibre_mem (mem_filter.mp h).1).2.2)
  have fam := selected_family cap safe dis room sub ind
  have paid (x) (hx : x ∈ A) : (fibre G A Y x).card ≤
      2 * (f x).card + allowance7 h (group G A Y x).card := by
    have total : (group G A Y x).card + (markedFibre G A Y x).card =
        (fibre G A Y x).card := card_filter_add_card_filter_not ..
    have inc : fibre G A Y x ⊆ Y.filter (G.Adj x) := fun _ t =>
      mem_filter.mpr ⟨(fibre_mem t).1,(fibre_mem t).2.2⟩
    have bound := (card_le_card inc).trans (few x hx)
    have single := one x
    have double := two x
    unfold allowance7
    split
    · have inside : f x ⊆ pool G A Y f :=
        fun _ e => mem_union.mpr (.inr (mem_biUnion.mpr ⟨x,hx,e⟩))
      have limited := fam.size hx
      have := fam.cap _ inside (safe_of_independent (ind x))
      omega
    · omega
  have full : ∀ x ∈ A, f x ⊆ fibre G A Y x :=
    fun x _ => (sub x).trans (filter_subset _ _)
  have sep : Disjoint (blank G A Y) (A.biUnion f) := by
    apply (disjoint_biUnion_right ..).mpr
    intro x hx
    refine disjoint_left.mpr fun y b u => ?_
    have := (mem_filter.mp b).2
    have := (fibre_mem (full x hx u)).2.1
    omega
  refine ⟨pool G A Y f,fam,?_⟩
  have costs := sum_le_sum paid
  rw [sum_add_distrib,← mul_sum,← single_count] at costs
  rw [pool,card_union_of_disjoint sep,card_biUnion (disjoint_fibres full),credit7]
  obtain ⟨a,b⟩ := clipped_count G A Y
  omega

/-- Returning an entire private group of size p leaves room h+1-p
for a safe set of its non-neighbours in the pool. Singleton contacts
cost at most h+2-p per group member. -/
def chargeFloor7 (h z p : ℕ) : ℕ :=
  let t := h+1-p
  z - (t*(t+3)/2 + p*(h+2-p))

theorem Family.charge7 (T : Family G A W p h) (k : G.CliqueFree 4) {x}
    (hx : x ∈ A) : chargeFloor7 h W.card (p x).card ≤ charge G W (p x) := by
  have empty := SafeDensity.size k (T.avoiders hx)
  have := T.volume k hx
  dsimp only [chargeFloor7]
  omega

/-- Slope and intercept for an upper bound on private credit. The
default slope exceeds the entire available charge, giving the elementary
cardinality bound after integer division. -/
def price7 (h z : ℕ) : ℕ × ℕ :=
  match h,z with
  | 7,29 => (4,20)
  | 6,22 | 6,23 => (2,8)
  | 5,11 => (5,25)
  | 5,12 => (6,30)
  | 5,13 => (6,29)
  | 5,14 => (4,18)
  | 5,15 | 5,16 => (3,12)
  | 5,17 => (2,8)
  | 4,8 | 4,9 => (3,12)
  | 4,10 => (4,16)
  | 4,11 | 4,12 | 4,13 | 3,7 | 3,8 => (1,3)
  | 3,6 => (2,6)
  | _,_ => (h*z+1,(h*z+1)*allowance7 h (h+1))

def firstForbidden (d : ℕ) := if d ≤ 11 then toll d + 1 else 0

def sevenTest (h z : ℕ) : Bool :=
  let d := 15-h
  let v := firstForbidden d
  let (a,u) := price7 h z
  ((List.range (h+2)).all fun b =>
    decide (a * allowance7 h b ≤ u + chargeFloor7 h z b)) &&
    decide (7*d+z < 72+v ∨
      a*(7*d+2*z) + d*u + (z*h - 2*ComparisonFloors.val (rowAt h) z) < a*(144+v))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem seven_checked : ((List.range 8).all fun h =>
    (List.range (roomAt h+1)).all fun z => sevenTest h z) = true := by decide +kernel

private theorem seven_arithmetic {s c : ℕ} (T : Family G A W p h) (k : G.CliqueFree 4)
    (room : A.card + h = 15) (low : 8 ≤ A.card)
    (budget : s + c ≤ 7 * A.card) (clip : 72 ≤ c + W.card)
    (twiceClip : 144 ≤ c + 2*W.card + credit7 h A p) :
    A.card ≤ 11 ∧ s ≤ toll A.card := by
  obtain ⟨size,floor⟩ := small_charge_seven k T.cap (by omega)
  have total := T.total k
  have test := List.all_eq_true.mp seven_checked h (List.mem_range.mpr (by omega))
  have ok := List.all_eq_true.mp test W.card (List.mem_range.mpr (by omega))
  unfold sevenTest at ok
  dsimp only at ok
  rw [show 15-h = A.card by omega] at ok
  obtain ⟨localTest,bound⟩ := Bool.and_eq_true_iff.mp ok
  let a := (price7 h W.card).1
  let u := (price7 h W.card).2
  have price (x) (hx : x ∈ A) : a * allowance7 h (p x).card ≤ u + charge G W (p x) := by
    have sz := T.size hx
    have result := List.all_eq_true.mp localTest (p x).card (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true result).trans (Nat.add_le_add_left (T.charge7 k hx) u)
  have aggregate := sum_le_sum price
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at aggregate
  have capCharge : (∑ x ∈ A, charge G W (p x)) ≤
      W.card*h - 2*ComparisonFloors.val (rowAt h) W.card := by omega
  have strict : s < firstForbidden A.card := by
    by_contra! failed
    have bad := (of_decide_eq_true bound).resolve_left (by omega)
    have mult := Nat.mul_le_mul_left a (show 144 + firstForbidden A.card ≤
        7*A.card + 2*W.card + credit7 h A p by omega)
    rw [Nat.mul_add a (7*A.card+2*W.card),credit7] at mult
    dsimp only [a,u] at *
    omega
  unfold firstForbidden at strict
  split at strict <;> omega

theorem exterior_ceiling_seven {s : ℕ} (k : G.CliqueFree 4) (cap : graphCap G 15)
    (safe : Safe G A) (dis : Disjoint A Y) (room : A.card + h = 15)
    (enough : 72 ≤ Y.card) (low : 8 ≤ A.card) (few : ∀ x ∈ A, degIn G Y x ≤ 7)
    (budget : s + clipped G A Y ≤ 7 * A.card) :
    A.card ≤ 11 ∧ s ≤ toll A.card := by
  obtain ⟨W,T,c,m⟩ := exterior_family_seven k cap safe dis room few
  exact seven_arithmetic T k room low budget (enough.trans c)
    (Nat.le_trans (show 144 ≤ 2 * Y.card by omega) m)

theorem limits_of_exterior_seven (k : G.CliqueFree 4) (cap : graphCap G 15) (sub : Q ≤ G)
    (eight : ∀ x ∈ sites Q, 8 ≤ Q.degree x) (many : order Q + 72 ≤ n) : Limits Q := by
  intro x hx
  let Y := univ \ sites Q
  let A := Q.neighborFinset x
  have enough : 72 ≤ Y.card := by
    rw [show Y = univ \ sites Q by rfl,card_sdiff_of_subset (subset_univ _),
      sites_card,card_univ,Fintype.card_fin]
    omega
  have sep : Disjoint A Y := (sdiff_disjoint.mono_right (neighbors_in Q x)).symm
  obtain ⟨few,budget⟩ := exterior_load k cap sub eight (neighbors_in Q x) (Subset.refl _)
  have safe : Safe G A := safe_link k (neighbors_mono sub x)
  have size : A.card = Q.degree x := card_neighborFinset_eq_degree ..
  have lo := eight x hx
  have high := DirectBand.cap_finset cap A safe
  have result := exterior_ceiling_seven (h := 15-A.card) k cap safe sep (by omega) enough
    (by omega) few budget
  rw [← size]
  exact result

end
end Order27

/-- Smaller supports would have at least 72 exterior vertices. The
corresponding degree and link-load ceilings force order at least 27. -/
theorem order_floor_cap15 (lo : 95 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 15) : OrderFloor G 24 := by
  intro Q w
  by_contra! small
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  have free := k.anti sub
  have lim := Order27.limits_of_exterior_seven k cap sub
    (fun _ hx => Order27.minimum free w.2 hx) (by omega)
  have := Order27.order_of_limits free w.2 lim
  omega

theorem excess_floor_cap15 (lo : 95 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) : 14 ≤ exc Q :=
  minimal_excess_fourteen (k.anti (fun _ _ e => (w.1 e).1)) w.2 (order_floor_cap15 lo k cap Q w)

end Erdos151.GeneralLower
