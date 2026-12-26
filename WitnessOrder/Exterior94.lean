import WitnessOrder.SlackOne

/-!
# Neighbourhood weight with 71 exterior positions

Charge the private groups as before, with the improved one-place
case. The same integer prices allow for an exterior smaller by r.
The degree-ten boundary can attain its last unit only if every
private group has six members.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


open Erdos151.Order67 SafeDensity

variable {G : SimpleGraph (Fin n)} {W Y : Finset (Fin n)} {h r : ℕ}
  {p : Fin n → Finset (Fin n)}

/-- The price has a shift of two, to include the negative ceilings. -/
def limit94 (d : ℕ) :=
  match d with
  | 8 => 15
  | 9 => 13
  | 10 => 10
  | 11 => 6
  | 12 => 1
  | _ => 0

def numerator94 (h z : ℕ) : ℕ × ℕ :=
  match h,z with
  | 7,29 => (10,50)
  | 6,20 => (13,65)
  | 6,21 => (13,63)
  | 6,22 => (4,16)
  | 6,23 => (5,20)
  | 5,11 => (10,50)
  | 5,12 => (10,48)
  | 5,13 => (8,36)
  | 5,14 => (6,24)
  | 5,15 => (8,32)
  | 5,16 | 5,17 => (10,40)
  | 4,8 => (6,24)
  | 4,9 => (8,32)
  | 4,10 => (7,26)
  | 4,11 => (4,12)
  | 4,12 => (6,18)
  | 4,13 => (1,3)
  | 3,5 => (2,6)
  | 3,6 => (4,12)
  | 3,7 | 3,8 => (5,15)
  | _,_ => (2*h*z+1,(2*h*z+1)*allowance7 h (h+1))

def exceptionalCost (d z : ℕ) := if d = 10 ∧ z ≠ 10 then 1 else 0

def test94 (h z : ℕ) : Bool :=
  let d := 15-h
  let v := limit94 d
  let b := exceptionalCost d z
  let (a,u) := numerator94 h z
  ((List.range (h+2)).all fun t =>
    decide (a*allowance7 h t ≤ u + 2*group_cost h z t)) &&
    decide (7*d+z+2+b ≤ 71+v ∨
      a*(7*d+2*z+2+b) + d*u + 2*(z*h - 2*ComparisonFloors.val (rowAt h) z) <
        a*(143+v))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem prices94 : ((List.range 8).all fun h =>
    (List.range (roomAt h+1)).all fun z => test94 h z) = true := by decide +kernel

theorem exterior94_price {s c : ℕ} (T : Family G A W p h) (k : G.CliqueFree 4)
    (room : A.card + h = 15) (low : 8 ≤ A.card)
    (budget : s + c ≤ 7 * A.card) (clip : 71 ≤ c + W.card + r)
    (twiceClip : 142 ≤ c + 2*W.card + credit7 h A p + 2*r) :
    s + 2 + exceptionalCost A.card W.card ≤ limit94 A.card + 2*r := by
  obtain ⟨size,floor⟩ := small_charge_seven k T.cap (by omega)
  have total := T.total k
  have test := List.all_eq_true.mp prices94 h (List.mem_range.mpr (by omega))
  have ok := List.all_eq_true.mp test W.card (List.mem_range.mpr (by omega))
  unfold test94 at ok
  dsimp only at ok
  rw [show 15-h = A.card by omega] at ok
  obtain ⟨localTest,bound⟩ := Bool.and_eq_true_iff.mp ok
  let a := (numerator94 h W.card).1
  let u := (numerator94 h W.card).2
  have price (x) (hx : x ∈ A) :
      a * allowance7 h (p x).card ≤ u + 2*charge G W (p x) := by
    have sz := T.size hx
    have result := List.all_eq_true.mp localTest (p x).card (List.mem_range.mpr (by omega))
    exact (of_decide_eq_true result).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (T.cost k hx)) u)
  have aggregate := sum_le_sum price
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at aggregate
  have capCharge : (∑ x ∈ A, charge G W (p x)) ≤
      W.card*h - 2*ComparisonFloors.val (rowAt h) W.card := by omega
  by_contra! failed
  have bad := (of_decide_eq_true bound).resolve_left (by omega)
  have mult := Nat.mul_le_mul_left a (show 143 + limit94 A.card ≤
      7*A.card + 2*W.card + 2 + exceptionalCost A.card W.card + credit7 h A p by omega)
  rw [Nat.mul_add a (7*A.card+2*W.card+2+exceptionalCost A.card W.card),credit7] at mult
  dsimp only [a,u] at *
  omega

theorem exterior94 {s : ℕ} (k : G.CliqueFree 4) (cap : graphCap G 15)
    (safe : Safe G A) (dis : Disjoint A Y) (room : A.card + h = 15)
    (enough : 71 ≤ Y.card + r) (low : 8 ≤ A.card) (few : ∀ x ∈ A, degIn G Y x ≤ 7)
    (budget : s + clipped G A Y ≤ 7 * A.card) :
    s + 2 ≤ limit94 A.card + 2*r ∧
    (A.card = 10 → (∃ y ∈ A, degIn G Y y ≤ 5) → s ≤ 7+2*r) := by
  obtain ⟨W,T,c,m⟩ := exterior_family_seven k cap safe dis room few
  have price := exterior94_price (r := r) T k room low budget (by omega) (by omega)
  refine ⟨by omega,?_⟩
  rintro d ⟨y,hy,small⟩
  rw [d] at price
  by_cases z : W.card = 10
  · have eq : h = 5 := by omega
    subst h
    have groupBound : (group G A Y y).card ≤ 5 := by
      apply le_trans _ small
      exact card_le_card fun i hi => mem_filter.mpr
        ⟨(fibre_mem (mem_filter.mp hi).1).1,(fibre_mem (mem_filter.mp hi).1).2.2⟩
    have bound (i) (hi : i ∈ A) : allowance7 5 (group G A Y i).card ≤ 6 := by
      have := T.size hi
      simp only [allowance7,if_neg (show ¬ 5 ≤ 1 by decide)]
      omega
    have strict := sum_lt_sum bound ⟨y,hy,by simp only [allowance7,if_neg (show ¬ 5 ≤ 1 by decide)]; omega⟩
    rw [sum_const,smul_eq_mul,d] at strict
    unfold credit7 at m
    omega
  simp [exceptionalCost,limit94,z] at price
  omega

def Envelope (Q : SimpleGraph (Fin n)) (r : ℕ) : Prop :=
  ∀ x ∈ sites Q,
    load Q (Q.neighborFinset x) + 2 ≤ limit94 (Q.degree x) + 2*r ∧
    (Q.degree x = 10 → (large Q (Q.neighborFinset x)).Nonempty →
      load Q (Q.neighborFinset x) ≤ 7+2*r)

theorem envelope94 (k : G.CliqueFree 4) (cap : graphCap G 15) (sub : Q ≤ G)
    (eight : ∀ x ∈ sites Q, 8 ≤ Q.degree x) (many : order Q + 71 ≤ n+r) :
    Envelope Q r := by
  intro x hx
  let Y := univ \ sites Q
  let A := Q.neighborFinset x
  have enough : 71 ≤ Y.card+r := by
    rw [show Y = univ \ sites Q by rfl,card_sdiff_of_subset (subset_univ _),
      sites_card,card_univ,Fintype.card_fin]
    omega
  have sep : Disjoint A Y := (sdiff_disjoint.mono_right (neighbors_in Q x)).symm
  obtain ⟨few,budget⟩ := exterior_load k cap sub eight (neighbors_in Q x) (Subset.refl _)
  have safe : Safe G A := safe_link k (neighbors_mono sub x)
  have size : A.card = Q.degree x := card_neighborFinset_eq_degree ..
  have lo := eight x hx
  have high := DirectBand.cap_finset cap A safe
  have result := exterior94 (h := 15-A.card) k cap safe sep (by omega) enough
    (by omega) few budget
  rw [← size]
  refine ⟨result.1,fun d h => result.2 d ?_⟩
  obtain ⟨y,hy⟩ := h
  obtain ⟨inA,dy⟩ := mem_filter.mp hy
  refine ⟨y,inA,?_⟩
  have le := deg_split G (subset_univ (sites Q)) y
  rw [deg_all] at le
  have inc : Q.neighborFinset y ⊆ (sites Q).filter (G.Adj y) := fun _ t =>
    mem_filter.mpr ⟨neighbors_in Q _ t,sub ((mem_neighborFinset _ _ _).mp t)⟩
  have b := card_le_card inc
  rw [card_neighborFinset_eq_degree] at b
  have := DirectBand.degree_cap k cap y
  change degIn G (sites Q) y + degIn G Y y = _ at le
  change Q.degree y ≤ degIn G (sites Q) y at b
  omega


end
end Erdos151.GeneralLower.Order27
