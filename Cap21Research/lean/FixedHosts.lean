import SurvivorProfiles

/-! Retain only the two width histograms and their available degree sums.
    For the three negative cases we can even drop parity, lower bounds,
    and the requirement that the two sides pass comparison separately. -/
namespace Erdos151.Adaptive.Trial
open Finset

structure Pool where
  widths : List (ℕ × ℤ)
  limit : ℤ

def Pool.total (p : Pool) (f : ℤ → ℤ) : ℤ :=
  (p.widths.map fun a => (a.1 : ℤ) * f a.2).sum

/-- After clearing a further denominator D, each new pair must come
    from an available width, and every width has its old multiplicity. -/
def Pool.Scores (p : Pool) (C : ℕ) (z : ℕ → ℤ) (D value : ℤ) : Prop :=
  ∃ (ι : Type) (A : Finset ι) (w : ι → ℤ) (l r c : ι → ℕ),
    (∀ i ∈ A, w i ∈ p.widths.map Prod.snd ∧ l i ≤ C ∧ r i ≤ C ∧
      (l i : ℤ) + r i ≤ w i) ∧
    (∀ f, D * p.total f = ∑ i ∈ A, (c i : ℤ) * f (w i)) ∧
    (∑ i ∈ A, (c i : ℤ) * ((l i : ℤ) + r i)) ≤ D * p.limit ∧
    value = ∑ i ∈ A, (c i : ℤ) * (z (l i) + z (r i))

/-- Limit for the active survivors, followed by the inactive vertices.
    The inactive flow fixes the latter degree sum. Allowing a smaller
    sum there only weakens the test. -/
structure FixedHosts where
  active : Pool
  inactive : Pool
  cap : ℕ
  score : ℕ → ℤ

def FixedHosts.Possible (h : FixedHosts) : Prop :=
  ∃ D a b : ℤ, 0 < D ∧ h.active.Scores h.cap h.score D a ∧
    h.inactive.Scores h.cap h.score D b ∧ 0 ≤ a + b

/-- Bound the change in comparison score per degree using the difference
    at t. For narrow rows split the available width as evenly as possible.
    All ordered degree pairs are checked, with no concavity assumption. -/
def increment (z : ℕ → ℤ) (t : ℕ) := z t - z (t-1)

def correction (z : ℕ → ℤ) (t : ℕ) (w : ℤ) : ℤ :=
  let u := min w.toNat (2*t)
  z (u/2) + z ((u+1)/2) - increment z t * u

def Pool.upper (p : Pool) (z : ℕ → ℤ) (t : ℕ) : ℤ :=
  increment z t * p.limit + p.total (correction z t)

def Pool.test (p : Pool) (C : ℕ) (z : ℕ → ℤ) (t : ℕ) : Bool :=
  decide (0 ≤ increment z t) &&
    (p.widths.map Prod.snd).dedup.all fun w =>
      (List.range (C+1)).all fun l => (List.range (C+1)).all fun r =>
        decide ((l : ℤ) + r ≤ w →
          z l + z r ≤ increment z t * ((l : ℤ) + r) + correction z t w)

theorem Pool.Scores.bound {p : Pool} {C t : ℕ} {z : ℕ → ℤ} {D value : ℤ}
    (s : p.Scores C z D value) (ok : p.test C z t) :
    value ≤ D * p.upper z t := by
  obtain ⟨ι,A,w,l,r,c,valid,hist,limit,rfl⟩ := s
  simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    List.mem_dedup,List.mem_range] at ok
  unfold upper
  rw [mul_add,mul_left_comm D,hist]
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left limit ok.1) le_rfl)
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  obtain ⟨hw,hl,hr,fit⟩ := valid i hi
  have b := ok.2 _ hw _ (Nat.lt_succ_of_le hl) _ (Nat.lt_succ_of_le hr) fit
  rw [mul_left_comm (increment z t),← mul_add]
  exact mul_le_mul_of_nonneg_left b (Int.natCast_nonneg _)

def FixedHosts.test (h : FixedHosts) (a b : ℕ) (v : ℤ) : Bool :=
  h.active.test h.cap h.score a && h.inactive.test h.cap h.score b &&
    decide (h.active.upper h.score a + h.inactive.upper h.score b = v ∧ v < 0)

theorem FixedHosts.exclude {h : FixedHosts} {a b : ℕ} {v : ℤ}
    (ok : h.test a b v) : ¬ h.Possible := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  rintro ⟨D,x,y,pos,act,idle,cmp⟩
  have le := add_le_add (act.bound ok.1.1) (idle.bound ok.1.2)
  rw [← mul_add,ok.2.1] at le
  exact (not_lt_of_ge (cmp.trans le)) (mul_neg_of_pos_of_neg pos ok.2.2)

#print axioms Pool.Scores.bound
#print axioms FixedHosts.exclude
end Erdos151.Adaptive.Trial

open Erdos151.Adaptive.Trial
set_option maxHeartbeats 0
set_option maxRecDepth 65536

namespace Erdos151.Cap20.Limit
open Role

/-- Ignore all terminal labels. Use only the original host contributions
    to the signed inactive flow and the total payment. -/
def fixed (n : ℕ) (L : Profile) : FixedHosts :=
  let widths (g : Role) := (L.filter fun a => decide (a.2.role = g)).map
    fun a => (a.1,a.2.x.width)
  let idleSum := ws L fun y => if y.graph then y.inactive else 0
  let total := ws L fun y => if y.graph then y.paid else 0
  ⟨⟨widths stay,total - idleSum⟩,⟨widths idle,idleSum⟩,20,
    fun d => Sample.z ⟨d1,⟨0,0,0,0,false⟩,0,0,d⟩ n⟩

theorem bound161 : (fixed 161 pairs161).test 13 17 (-120) := by decide +kernel

theorem noRetag161 : ¬ (fixed 161 pairs161).Possible :=
  FixedHosts.exclude bound161

#print axioms bound161
#print axioms noRetag161
end Erdos151.Cap20.Limit

namespace Erdos151.Cap21.Limit
open Role

/-- Ignore all terminal labels. Use only the original host contributions
    to the signed inactive flow and the total payment. -/
def fixed (n : ℕ) (L : Profile) : FixedHosts :=
  let widths (g : Role) := (L.filter fun a => decide (a.2.role = g)).map
    fun a => (a.1,a.2.x.width)
  let idleSum := ws L fun y => if y.graph then y.inactive else 0
  let total := ws L fun y => if y.graph then y.paid else 0
  ⟨⟨widths stay,total - idleSum⟩,⟨widths idle,idleSum⟩,21,
    fun d => Sample.z ⟨d1,⟨0,0,0,0,false⟩,0,0,d⟩ n⟩

theorem bound176 : (fixed 176 pairs176).test 14 17 (-128) := by decide +kernel

theorem noRetag176 : ¬ (fixed 176 pairs176).Possible :=
  FixedHosts.exclude bound176

#print axioms bound176
#print axioms noRetag176

theorem bound178 : (fixed 178 pairs178).test 15 17 (-2996) := by decide +kernel

theorem noRetag178 : ¬ (fixed 178 pairs178).Possible :=
  FixedHosts.exclude bound178

#print axioms bound178
#print axioms noRetag178
end Erdos151.Cap21.Limit
