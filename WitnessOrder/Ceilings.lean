import WitnessOrder.Small
import WitnessOrder.Charge

/-!
Local ceilings from clipped exterior contacts. Natural counts for
charges, ordered mass for the comparison graph.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q : SimpleGraph (Fin n)} {H A B : Finset (Fin n)} {x y v : Fin n}

open Erdos151.Order67 SafeDensity

variable {G : SimpleGraph (Fin n)} {W Y P : Finset (Fin n)} {h : ℕ}

private theorem local_arithmetic {d s z c b C : ℕ}
    (room : d + h = 14) (low : 8 ≤ d)
    (bound : z ≤ roomAt h)
    (floor : 2 * ComparisonFloors.val (rowAt h) z + C ≤ z * h)
    (budget : s + c ≤ 6 * d)
    (clip : 59 ≤ c + z)
    (twiceClip : 118 ≤ c + 2*z + b)
    (easy : b ≤ d * max 2 (h+1))
    (scaled : 2 ≤ h → (z - (h+1)) * b ≤ d * ((z - (h+1)) * h) + C)
    (four : h = 4 → 12 ≤ z → 2 * b ≤ d * 6 + C) :
    d ≤ 11 ∧ s ≤ toll d := by
  have range : h ≤ 6 := by omega
  interval_cases h
  · change z ≤ 0 at bound
    rw [show d = 14 by omega] at easy
    omega
  · change z ≤ 2 at bound
    rw [show d = 13 by omega] at easy
    omega
  · change z ≤ 5 at bound
    rw [show d = 12 by omega] at easy
    by_cases small : z ≤ 4
    · omega
    specialize scaled (by decide)
    rw [show d = 12 by omega,show z = 5 by omega] at scaled
    rw [show z = 5 by omega] at floor
    change 2 * 5 + C ≤ 5 * 2 at floor
    omega
  · change z ≤ 8 at bound
    have hd : d = 11 := by omega
    rw [hd] at easy ⊢
    change 11 ≤ 11 ∧ s ≤ 2
    by_cases small : z ≤ 5
    · omega
    specialize scaled (by decide)
    rw [hd] at scaled
    interval_cases z <;> norm_num [rowAt,ComparisonFloors.val,ComparisonFloors.core3]
      at floor scaled <;> omega
  · change z ≤ 13 at bound
    have hd : d = 10 := by omega
    rw [hd] at easy ⊢
    change 10 ≤ 11 ∧ s ≤ 6
    by_cases small : z ≤ 7
    · omega
    specialize scaled (by decide)
    rw [hd] at scaled
    specialize four rfl
    interval_cases z <;> norm_num [rowAt,ComparisonFloors.val,ComparisonFloors.core4]
      at floor scaled <;> omega
  · change z ≤ 17 at bound
    rw [show d = 9 by omega]
    change 9 ≤ 11 ∧ s ≤ 12
    omega
  · change z ≤ 23 at bound
    rw [show d = 8 by omega]
    change 8 ≤ 11 ∧ s ≤ 12
    omega

theorem exterior_ceiling {s : ℕ} (k : G.CliqueFree 4) (cap : graphCap G 14)
    (safe : Safe G A) (dis : Disjoint A Y) (room : A.card + h = 14)
    (enough : 59 ≤ Y.card) (low : 8 ≤ A.card) (few : ∀ x ∈ A, degIn G Y x ≤ 6)
    (budget : s + clipped G A Y ≤ 6 * A.card) :
    A.card ≤ 11 ∧ s ≤ toll A.card := by
  obtain ⟨W,T,c,m⟩ := exterior_family k cap safe dis room few
  obtain ⟨size,floor⟩ := small_charge k T.cap (by omega)
  have total := T.total k
  refine local_arithmetic (C := ∑ x ∈ A, charge G W (group G A Y x)) room low size
    ?_ budget (enough.trans c) (Nat.le_trans (show 118 ≤ 2 * Y.card by omega) m) T.easy (T.scaled k) ?_
  · omega
  · rintro rfl
    exact T.four k

/-- The degree budget holds on every subset of the support. No edges
outside the support are used in the weight of a witness vertex. -/
theorem exterior_load {C : ℕ} (k : G.CliqueFree 4) (cap : graphCap G C) (sub : Q ≤ G)
    (eight : ∀ x ∈ sites Q, 8 ≤ Q.degree x) (inside : A ⊆ sites Q)
    (out : Y ⊆ univ \ sites Q) :
    (∀ x ∈ A, degIn G Y x ≤ C-8) ∧ load Q A + clipped G A Y ≤ (C-8) * A.card := by
  have row (x) (hx : x ∈ A) : wt Q x + degIn G Y x ≤ C-8 := by
    have sum := deg_split G (subset_univ (sites Q)) x
    rw [deg_all] at sum
    have le := deg_mono G out x
    have inc : Q.neighborFinset x ⊆ (sites Q).filter (G.Adj x) := fun _ h =>
      mem_filter.mpr ⟨neighbors_in Q _ h,sub ((mem_neighborFinset _ _ _).mp h)⟩
    have d : Q.degree x ≤ degIn G (sites Q) x := by
      rw [← card_neighborFinset_eq_degree]
      exact card_le_card inc
    have := eight _ (inside hx)
    have := DirectBand.degree_cap k cap x
    unfold wt
    omega
  refine ⟨fun x hx => (Nat.le_add_left ..).trans (row x hx),?_⟩
  have rev : ∑ y ∈ Y, degIn G A y = ∑ x ∈ A, degIn G Y x := by
    have e := cross_comm G Y A
    simp_rw [cutMass,valence,← Nat.cast_sum] at e
    exact_mod_cast e
  have clip : clipped G A Y ≤ ∑ y ∈ Y, degIn G A y :=
    sum_le_sum (fun _ _ => min_le_right ..)
  rw [rev] at clip
  have total := sum_le_sum row
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm] at total
  exact (Nat.add_le_add_left clip _).trans total

/-- Every supported vertex satisfies the local bounds once there are
at least 59 exterior vertices. Minimality is not needed here. -/
theorem limits_of_exterior (k : G.CliqueFree 4) (cap : graphCap G 14) (sub : Q ≤ G)
    (eight : ∀ x ∈ sites Q, 8 ≤ Q.degree x) (many : order Q + 59 ≤ n) : Limits Q := by
  intro x hx
  let Y := univ \ sites Q
  let A := Q.neighborFinset x
  have enough : 59 ≤ Y.card := by
    rw [show Y = univ \ sites Q by rfl,card_sdiff_of_subset (subset_univ _),
      sites_card,card_univ,Fintype.card_fin]
    omega
  have sep : Disjoint A Y := (sdiff_disjoint.mono_right (neighbors_in Q x)).symm
  obtain ⟨few,budget⟩ := exterior_load k cap sub eight (neighbors_in Q x) (Subset.refl _)
  have safe : Safe G A := safe_link k (neighbors_mono sub x)
  have size : A.card = Q.degree x := card_neighborFinset_eq_degree ..
  have lo := eight x hx
  have high := DirectBand.cap_finset cap A safe
  have result := exterior_ceiling (h := 14-A.card) k cap safe sep (by omega) enough
    (by omega) few budget
  rw [← size]
  exact result

end
end Erdos151.GeneralLower.Order27
