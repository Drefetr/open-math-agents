import MaxValid
import MaxAttained
import MaxCertificates

/-! Exact integral bare crossing maxima at (94,35,−20). Upper bounds
    range over the full joint profile domain. The lower bounds use
    one profile per branch that works in both incidence modes. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell Erdos151.Cap21.Limit.Maximum
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support Prices)
open Erdos151.Cap19 (Bounds)

variable {b : Branch} {f : Support}

/-- Arbitrary denominator, first host, H and degree-eight count. -/
theorem maximum177 (vb : b.valid 35) (ok : retained f b) (sharp : Bool) :
    IsGreatest {X : ℕ | ∃ h a D L U, jointBare b f h a X 177 D L U sharp} (maxCrossing f b) :=
  optimal allRates allPoints vb ok sharp

theorem maximumWitness177 (vb : b.valid 35) (ok : retained f b) :
    ∃ h a D L U, Eight.valid 94 35 b f h a ∧ firstUnit D L (First.root f) ∧
      ∀ sharp, jointBare b f h a (maxCrossing f b) 177 D L U sharp :=
  attaining allPoints vb ok

/-- Include the previously excluded first-host branch as an empty set. -/
theorem maximumClassification177 (vb : b.valid 35) (region : First.region f b) (sharp : Bool)
    (x : ℕ) : IsGreatest (bareCounts f b sharp) x ↔ retained f b ∧ x = maxCrossing f b := by
  constructor
  · intro best
    obtain ⟨h,a,D,L,U,joint⟩ := best.1
    have ok := (bareClassification177 vb region sharp).mp ⟨h,a,x,D,L,U,joint⟩
    exact ⟨ok,best.unique (maximum177 vb ok sharp)⟩
  · rintro ⟨ok,rfl⟩
    exact maximum177 vb ok sharp

/-- The union over retained branches consists of exactly 0 through 35.
    In fact each value is the maximum of some branch. -/
theorem maximumSpectrum177 (sharp : Bool) (x : ℕ) :
    (∃ (f : Support) (b : Branch), b.valid 35 ∧ retained f b ∧ x ∈ bareCounts f b sharp)
      ↔ x ≤ 35 := by
  constructor
  · rintro ⟨f,b,vb,ok,mem⟩
    exact le_trans ((maximum177 vb ok sharp).2 mem) (maximumRange177 vb ok).1
  · intro hx
    obtain ⟨f,b,vb,ok,rfl⟩ := maximumValues177 x hx
    exact ⟨f,b,vb,ok,(maximum177 vb ok sharp).1⟩

theorem crossing35_iff (vb : b.valid 35) (ok : retained f b) (sharp : Bool) :
    35 ∈ bareCounts f b sharp ↔ (f,b) = (⟨false,true⟩,⟨2,2⟩) := by
  obtain ⟨le,iff⟩ := maximumRange177 vb ok
  rw [← iff]
  exact ⟨fun mem => le_antisymm le ((maximum177 vb ok sharp).2 mem),
    fun eq => eq ▸ (show maxCrossing f b ∈ bareCounts f b sharp from (maximum177 vb ok sharp).1)⟩

/-- Each maximum obstructs every signed price at legal nested counts. -/
theorem maximumObstruction177 (vb : b.valid 35) (ok : retained f b) :
    ∃ h a, Eight.valid 94 35 b f h a ∧ maxCrossing f b ≤ Bare.ceiling (problem 177) 35 ∧
      First.Candidate (problem 177) (-20) (First.root f) ∧
      ∀ (o : PriceCheck.Paired.Offer) (w : Prices) (rate price fee : ℤ) (l : Bounds) (c : ℕ),
        ¬ Bare.Fits b f h a (maxCrossing f b) (First.root f) (problem 177)
          o w rate price fee 94 35 (-20) l c := by
  obtain ⟨h,a,D,L,U,valid,unit,all⟩ := maximumWitness177 vb ok
  exact ⟨h,a,valid,(maximumRange177 vb ok).1.trans (by decide),firstCandidate177 f,
    fun _ _ _ _ _ _ _ => bareObstruction unit (all _)⟩

/-- Each of the four support choices has its unique peak at the same pair. -/
def forkPeak (f : Support) : ℕ :=
  34 + (if f.high then 1 else 0) - (if f.fringe then 2 else 0)

set_option maxRecDepth 131072 in
set_option maxHeartbeats 0 in
theorem forkPeakGrid177 :
    (Fork.choices.all fun t => retained t ⟨2,2⟩) = true ∧
    (retainedBranches.all fun t => decide (maxCrossing t.1 t.2 ≤ forkPeak t.1 ∧
      (maxCrossing t.1 t.2 = forkPeak t.1 ↔ t.2 = ⟨2,2⟩))) = true := by
  decide +kernel

theorem forkBound177 (vb : b.valid 35) (ok : retained f b) :
    maxCrossing f b ≤ forkPeak f ∧ (maxCrossing f b = forkPeak f ↔ b = ⟨2,2⟩) :=
  of_decide_eq_true (List.all_eq_true.mp forkPeakGrid177.2 (f,b) (mem_retained.mpr ⟨vb,ok⟩))

theorem forkMaximum177 (f : Support) (sharp : Bool) :
    IsGreatest {x : ℕ | ∃ b : Branch, b.valid 35 ∧ retained f b ∧ x ∈ bareCounts f b sharp}
      (forkPeak f) := by
  have ok := List.all_eq_true.mp forkPeakGrid177.1 f (Fork.mem_choices f)
  have valid : (⟨2,2⟩ : Branch).valid 35 := by unfold Branch.valid; decide
  refine ⟨⟨⟨2,2⟩,valid,ok,?_⟩,?_⟩
  · rw [← (forkBound177 valid ok).2.mpr rfl]
    exact (maximum177 valid ok sharp).1
  · rintro x ⟨p,vp,keep,mem⟩
    exact le_trans ((maximum177 vp keep sharp).2 mem) (forkBound177 vp keep).1

#print axioms forkPeakGrid177
#print axioms forkBound177
#print axioms forkMaximum177
#print axioms maximum177
#print axioms maximumWitness177
#print axioms maximumClassification177
#print axioms maximumSpectrum177
#print axioms crossing35_iff
#print axioms maximumObstruction177
end Erdos151.Cap21.Paired
