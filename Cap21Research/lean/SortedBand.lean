import SortedVector

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 5000000
open StepSix (Clip reserve exact_above selected)
open StepFour (tally high observe)
open Erdos151.PriceCheck.Paired.Live.Second
open scoped Classical

structure Counts where
  c0 : ℕ
  c1 : ℕ
  c2 : ℕ
  c3 : ℕ
  c4 : ℕ
  c5 : ℕ
  c6 : ℕ
  c7 : ℕ
  c8 : ℕ
  c9 : ℕ
  c10 : ℕ
  c11 : ℕ

def Counts.ordered (c : Counts) :=
  c.c0 ≤ 6 ∧ c.c1 ≤ c.c0 ∧ c.c2 ≤ c.c1 ∧ c.c3 ≤ c.c2 ∧ c.c4 ≤ c.c3 ∧ c.c5 ≤ c.c4 ∧ c.c6 ≤ c.c5 ∧ c.c7 ≤ c.c6 ∧ c.c8 ≤ c.c7 ∧ c.c9 ≤ c.c8 ∧ c.c10 ≤ c.c9 ∧ c.c11 ≤ c.c10

structure Band (D : ℤ) (L : Profile) (c : Counts) : Prop where
  ord : c.ordered
  neg : Clip D (ws L (bandWeight (-1))) c.c0
  zero : Clip D (ws L (bandWeight (0))) c.c1
  one : Clip D (ws L (bandWeight (1))) c.c2
  two : Clip D (ws L (bandWeight (2))) c.c3
  three : Clip D (ws L (bandWeight (3))) c.c4
  four : Clip D (ws L (bandWeight (4))) c.c5
  five : Clip D (ws L (bandWeight (5))) c.c6
  six : Clip D (ws L (bandWeight (6))) c.c7
  seven : Clip D (ws L (bandWeight (7))) c.c8
  eight : Clip D (ws L (bandWeight (8))) c.c9
  nine : Clip D (ws L (bandWeight (9))) c.c10
  ten : Clip D (ws L (bandWeight (10))) c.c11

variable {D : ℤ} {L : Profile} {z : CutRow} {v w t r y : State}

theorem clips (u : sixthUnit D L z v w t r y) (g : ℤ) :
    Clip D (ws L (bandWeight g)) (tally (high g) (selected z v w t r y)) := by
  have eq : bandWeight g = observe (high g) := by
    funext i
    unfold bandWeight observe high State.score
    split <;> rfl
  have low (h : tally (high g) (selected z v w t r y) < 6) : y.score-26 < g := by
    by_contra! h'
    have l1 := u.2.1.1
    have l2 := u.1.2.1.1
    have l3 := u.1.1.2.1.1
    have l4 := u.1.1.1.2.1.1
    have l5 := u.1.1.1.1.2.1.2.2
    have a : high g y := h'
    have b : high g r := by unfold high; omega
    have c : high g t := by unfold high; omega
    have d : high g w := by unfold high; omega
    have e : high g v := by unfold high; omega
    have f : high g ⟨z,z.excess,z.b⟩ := by change g ≤ initial z-26; omega
    simp [StepFour.tally,selected,StepFive.selected,StepFour.selected,a,b,c,d,e,f] at h
  rw [eq]
  refine ⟨reserve u _,?_⟩
  intro lt
  exact exact_above u (fun i hi => by unfold high at hi; have := low lt; omega)

theorem toBand (u : sixthUnit D L z v w t r y) : ∃ c, Band D L c := by
  let xs := selected z v w t r y
  let count := fun g => tally (high g) xs
  have sub {p q : State → Prop} (h : ∀ i, q i → p i) : tally q xs ≤ tally p xs :=
    (StepFour.cancel h).symm ▸ Nat.le_add_left _ _
  have mono {a b : ℤ} (h : a ≤ b) : count b ≤ count a :=
    sub fun _ hi => h.trans hi

  have tot : count (-1) ≤ 6 := List.length_filter_le _ _
  exact ⟨⟨count (-1),count (0),count (1),count (2),count (3),count (4),count (5),count (6),count (7),count (8),count (9),count (10)⟩,
    ⟨tot,mono (by decide),mono (by decide),mono (by decide),mono (by decide),mono (by decide),mono (by decide),mono (by decide),mono (by decide),mono (by decide),mono (by decide),mono (by decide)⟩,
    clips u _,clips u _,clips u _,clips u _,clips u _,clips u _,clips u _,clips u _,clips u _,clips u _,clips u _,clips u _⟩

def Counts.atMostOne (c : Counts) (sec : ℕ) : Prop :=
  (sec = 0 ∧ c.c2 ≤ 1) ∨
  (sec = 1 ∧ c.c3 ≤ 1) ∨
  (sec = 2 ∧ c.c4 ≤ 1) ∨
  (sec = 3 ∧ c.c5 ≤ 1) ∨
  (sec = 4 ∧ c.c6 ≤ 1) ∨
  (sec = 5 ∧ c.c7 ≤ 1) ∨
  (sec = 6 ∧ c.c8 ≤ 1) ∨
  (sec = 7 ∧ c.c9 ≤ 1) ∨
  (sec = 8 ∧ c.c10 ≤ 1) ∨
  (sec = 9 ∧ c.c11 ≤ 1)

instance (c : Counts) (sec : ℕ) : Decidable (c.atMostOne sec) := by
  unfold Counts.atMostOne
  infer_instance

theorem Counts.small {i : Counts} (ht : Band D L i) (pos : 0 < D) {sec : ℕ}
    (small : i.atMostOne sec) :
    ws L (bandWeight ((sec:ℤ)+1)) ≤ D := by
  have aux {W j} (h : Clip D W j) (le : j ≤ 1) : W ≤ D := by
    rw [h.2 (by omega)]
    simpa using mul_le_mul_of_nonneg_left (show (j:ℤ) ≤ 1 by omega) pos.le
  rcases small with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
  · exact aux ht.one h
  · exact aux ht.two h
  · exact aux ht.three h
  · exact aux ht.four h
  · exact aux ht.five h
  · exact aux ht.six h
  · exact aux ht.seven h
  · exact aux ht.eight h
  · exact aux ht.nine h
  · exact aux ht.ten h

open ImmediateFee Erdos151.Adaptive.Immediate
variable {U : Entries}

def Debit (D : ℤ) (L : Profile) (U : Entries) (z : CutRow) (sec : ℕ) :=
  2*ws L (due (sec+26) 1 0) ≤ (jointSeven L (tags U)).slack2 +
    2*D*charge (sec+26) 1 0 z

/-- Raising the second height weakens the fee *after* cancelling a
whole copy of the first root. The remaining weights are nonnegative. -/
theorem raised (pos : 0 < D) (unit : sixthUnit D L z v w t r y)
    (paid : bill D L U [⟨z,z.excess,z.b⟩] v.score 0 ≤ 0)
    (sec : ℕ) (small : ws L (bandWeight ((sec:ℤ)+1)) ≤ D) : Debit D L U z sec := by
  have first := unit.1.1.1.1.1
  have second := unit.1.1.1.1
  have le : v.score ≤ (sec:ℤ)+26 := by
    by_contra! bad
    have test : 2*D ≤ ws L (bandWeight ((sec:ℤ)+1)) := by
      obtain ⟨_,compat,step,eq⟩ := second
      have high : (sec:ℤ)+1 ≤ v.score-26 := by omega
      have cap := compat.2.2
      by_cases same : v.hit z z.excess z.b
      · rw [if_pos same,← two_mul] at step
        refine le_trans step (Seven.ws_mono ?_)
        intro i _
        simp only [stepWeight,bandWeight]
        split
        · rename_i h
          rw [if_pos ⟨h.1,by rw [h.2.2.1,h.2.2.2]; exact high⟩]
        · split <;> decide
      · rw [if_neg same,add_zero] at step
        rw [two_mul]
        refine le_trans (add_le_add first.1 step) ?_
        rw [firstMass,← At178.ws_plus]
        apply Seven.ws_mono
        intro i _
        simp only [firstWeight,stepWeight,bandWeight]
        split
        · rename_i h
          obtain ⟨pre,r,e,b⟩ := h
          rw [← First.same_iff.mp r,e,b,if_neg (fun h => same h.2),
            if_pos ⟨pre,by change (sec:ℤ)+1 ≤ initial z - 26; omega⟩,add_zero]
        · rw [zero_add]
          split
          · rename_i h
            rw [if_pos ⟨h.1,by rw [h.2.2.1,h.2.2.2]; exact high⟩]
          · split <;> decide

    omega
  change 2*ws L (due v.score 1 0) - _ - 2*D*(0+(charge v.score 1 0 z + 0)) ≤ 0 at paid
  let diff := charge v.score 1 0 z - charge (sec+26) 1 0 z
  have mono (x) : charge (sec+26) 1 0 x ≤ charge v.score 1 0 x := by
    unfold charge need
    omega
  have nn : 0 ≤ diff := sub_nonneg.mpr (mono _)
  have credit := mul_le_mul_of_nonneg_left first.1 nn
  unfold firstMass at credit
  have weaker : ws L (due (sec+26) 1 0) + diff*ws L (firstWeight z) ≤ ws L (due v.score 1 0) := by
    rw [← Seven.ws_mul,← At178.ws_plus]
    apply Seven.ws_mono
    intro i _
    unfold firstWeight
    split
    · rename_i hit
      have eq := First.same_iff.mp hit.2.1
      simp only [due,if_pos (show i.2.gone from Or.inl hit.1),mul_one]
      unfold diff
      rw [← eq]
      omega
    · rw [mul_zero,add_zero]
      unfold due
      split
      · apply mono
      · exact le_rfl
  unfold Debit
  unfold diff at credit weaker
  linarith only [paid,credit,weaker]

/-- Keep just the cardinality-zero bill at step one. This intermediate
relaxation is used for every negative certificate. -/
def Single (b : Layers.Branch) (f : Fork.Support) (h a X Z : ℕ)
    (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) :=
  jointZ b f h a X Z 177 D L U sharp ∧
    ∃ z v w t r y, sixthUnit D L z v w t r y ∧
      bill D L U [⟨z,z.excess,z.b⟩] v.score 0 ≤ 0

theorem forget {b f h a X Z sharp} (p : jointSorted b f h a X Z 177 D L U sharp) :
    Single b f h a X Z D L U sharp := by
  obtain ⟨prior,z,v,w,t,r,y,g,unit⟩ := p
  have check : test D L U [⟨z,z.excess,z.b⟩] v.score := List.all_eq_true.mp
    unit.2.2.2 1 (by simp [history])
  exact ⟨prior,z,v,w,t,r,y,unit.1,test_iff.mp check 0 (Nat.zero_le _)⟩

#print axioms forget
#print axioms raised
#print axioms toBand
end Erdos151.Cap21.Limit.Sorted
