import FifthBand

/-! Integral copies at a score threshold.
For any finite partition of the high rows, count full units within each
class. Masses from different classes cannot pay for one whole state. -/
namespace Erdos151.Cap21.Limit.StepFive
open Erdos151.PriceCheck.Paired.Live Second
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open LiveCell hiding tally
open StepFour (tally observe high)
open scoped Classical

variable {D : ℤ} {L : Profile} {z : CutRow} {v w t r : State} {n : ℕ}

def weight (g : ℤ) (c : State → Fin n) (i : Fin n) (y : Sample) :=
  if y.role = Role.pre ∧ g ≤ 3*y.e+2*y.B-26 ∧ c ⟨y.x,y.e,y.B⟩ = i then (1:ℤ) else 0

private theorem partition_count (xs : List State) (g : ℤ) (c : State → Fin n) :
    ∑ i : Fin n, (tally (fun s => high g s ∧ c s = i) xs : ℤ) = (tally (high g) xs:ℤ) := by
  induction xs with
  | nil => simp [tally]
  | cons x xs ih =>
    have step (p : State → Prop) : (tally p (x::xs):ℤ) =
        (tally p xs:ℤ) + (if p x then 1 else 0) := by
      by_cases h : p x <;> simp [tally,h]
    simp only [step,Finset.sum_add_distrib,ih]
    by_cases h : high g x <;> simp [h]

theorem partition (pos : 0 < D) (u : fifthUnit D L z v w t r)
    (g : ℤ) (c : State → Fin n) (many : 5*D ≤ ws L (bandWeight g)) :
    5 ≤ ∑ i : Fin n, ws L (weight g c i) / D := by
  have all : 5 ≤ (tally (high g) (selected z v w t r):ℤ) := by
    by_cases low : high g r
    · have a := u.2.1.1
      have b := u.1.2.1.1
      have e := u.1.1.2.1.1
      have d := u.1.1.1.2.1.2.2
      have hr := low
      unfold high at hr
      have p : high g t := by unfold high; omega
      have q : high g w := by unfold high; omega
      have i : high g v := by unfold high; omega
      have j : high g ⟨z,z.excess,z.b⟩ := by change g ≤ initial z-26; omega
      simp [selected,StepFour.selected,tally,low,p,q,i,j]
    · have eq : bandWeight g = observe (high g) := by
        funext i
        unfold bandWeight observe high State.score
        split <;> rfl
      rw [eq,exact_above u (q:=high g) (by intro i h; unfold high at h low; omega),
        mul_comm D] at many
      exact le_of_mul_le_mul_right many pos
  rw [← partition_count _ _ c] at all
  refine all.trans (Finset.sum_le_sum ?_)
  intro i _
  rw [Int.le_ediv_iff_mul_le pos,mul_comm]
  have eq : weight g c i = observe (fun s => high g s ∧ c s = i) := by
    funext y
    unfold weight observe high State.score
    split <;> rfl
  rw [eq]
  exact reserve u _

/-- Split off two types at shifted score one according to the initial
    bare degree into the active set. Keep all other high rows together. -/
def tag (s : State) : Fin 3 :=
  if s.score = 27 ∧ s.x.a = 4 then 1 else if s.score = 27 ∧ s.x.a = 5 then 2 else 0

def short (D : ℤ) (L : Profile) :=
  0 < D ∧ 5*D ≤ ws L (bandWeight 1) ∧
  ws L (weight 1 tag 0)/D + ws L (weight 1 tag 1)/D + ws L (weight 1 tag 2)/D < 5

instance (D : ℤ) (L : Profile) : Decidable (short D L) := by unfold short; infer_instance

theorem short.impossible (test : short D L) : ¬ fifthUnit D L z v w t r := by
  intro u
  have h := partition test.1 u 1 tag test.2.1
  simp only [Fin.sum_univ_succ,Fin.sum_univ_zero,add_zero] at h
  have bad := test.2.2
  rw [add_assoc] at bad
  exact not_lt_of_ge h bad

#print axioms partition
#print axioms short.impossible
end Erdos151.Cap21.Limit.StepFive
