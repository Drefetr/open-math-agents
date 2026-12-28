import SortedRanges177
import SortedEnds177
import SortedExclusions
import ImmediateBridge
import ImmediateProjection
import Sixth177
import SortedBridge

/-! Exact bare crossing projection with a shared chronological prefix and
all sorted immediate-loss fees at the cell (94, 35, -20). -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch)
open Fork (Support Prices)
open Erdos151.Cap19 (Bounds)
open Maximum (Point)
open Sorted (blocked)

variable {f : Support} {b : Branch} {X : ℕ}

def sortedCounts (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) : Set ℕ :=
  {Z | ∃ h a D L U, jointSorted b f h a X Z 177 D L U sharp}

/-- One sextuple per interval, with fixed states. All integer counts except X are fixed,
    and the same profile works for either incidence mode. -/
theorem sortedWitness177 (hit : ((f,b),X) ∈ sortedTable) :
    ∃ h a z v w t r y g D, Eight.valid 94 35 b f h a ∧ 0 < D ∧
      First.Candidate (problem 177) (-20) z ∧ Second.Candidate (problem 177) (-20) z v ∧
      Third.Candidate (problem 177) (-20) z v w ∧
      Fourth.Candidate (problem 177) (-20) z v w t ∧
      Fifth.Candidate (problem 177) (-20) z v w t r ∧
      Sixth.Candidate (problem 177) (-20) z v w t r y ∧
      ∀ x ≤ X, ∃ L U, sortedUnit D L U z v w t r y g ∧
        ∀ sharp, jointZ b f h a x (ZCount.least f) 177 D L U sharp := by
  obtain ⟨hi,mem,le⟩ := sortedEndFor177 hit
  obtain ⟨h,a,z,v,w,t,r,y,g,left,right⟩ := sortedEnds177 _ mem
  obtain ⟨D,pos,all⟩ := Sorted.common left right
  obtain ⟨_,_,_,checked,zero⟩ := left
  have unit := checked.1
  have live := (zero false).1.1.live
  exact ⟨h,a,z,v,w,t,r,y,g,D,(zero false).1.admissible,pos,thirdFirst177 unit.1.1.1.1.1 live,
    secondCandidate177 unit.1.1.1.1 live,thirdCandidate177 unit.1.1.1 live,
    fourthCandidate177 unit.1.1 live,fifthCandidate177 unit.1 live,sixthCandidate177 unit live,
    fun x hx => all x (Nat.zero_le _) (hx.trans le)⟩

theorem sortedMinimum177 (hit : ((f,b),X) ∈ sortedTable) (sharp : Bool) :
    IsLeast (sortedCounts f b sharp X) (ZCount.least f) := by
  obtain ⟨h,a,z,v,w,t,r,y,g,D,_,_,_,_,_,_,_,_,all⟩ := sortedWitness177 hit
  obtain ⟨L,U,unit,both⟩ := all X le_rfl
  have old := (sortedLookup177 _ _ _).mp hit
  refine ⟨⟨h,a,D,L,U,both sharp,_,_,_,_,_,_,_,unit⟩,?_⟩
  rintro Z ⟨h',a',d,l,u,p⟩
  exact (sixthMinimum177 old.1 sharp).2 ⟨h',a',d,l,u,p.previous⟩

theorem sortedTable177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    ((f,b),X) ∈ sortedTable ↔ b.valid 35 ∧ retained f b ∧
      (sortedCounts f b sharp X).Nonempty := by
  constructor
  · intro hit
    obtain ⟨vb,ok,_⟩ := (sixthTable177 _ _ sharp _).mp ((sortedLookup177 _ _ _).mp hit).1
    exact ⟨vb,ok,_,(sortedMinimum177 hit sharp).1⟩
  · rintro ⟨vb,ok,Z,h,a,D,L,U,p⟩
    have old := (sixthTable177 f b sharp X).mpr ⟨vb,ok,Z,h,a,D,L,U,p.previous⟩
    refine (sortedLookup177 _ _ _).mpr ⟨old,?_⟩
    rintro ⟨f',b',y⟩ bad rfl rfl
    exact lt_of_not_ge fun hx => Sorted.impossible bad hx p

theorem sortedProjection177 (sharp : Bool) :
    sortedTable.Nodup ∧ sortedTable.length = 444 ∧
    ∀ f b X, ((f,b),X) ∈ sortedTable ↔ b.valid 35 ∧ retained f b ∧
      (sortedCounts f b sharp X).Nonempty :=
  ⟨sortedSize177.1,sortedSize177.2.1,fun f b => sortedTable177 f b sharp⟩

theorem sortedRange177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    (b.valid 35 ∧ retained f b ∧ (sortedCounts f b sharp X).Nonempty) ↔
      ∃ hi, (⟨f,b,hi⟩ : Point) ∈ sortedEnds ∧ X ≤ hi :=
  (sortedTable177 f b sharp X).symm.trans (sortedIntervals177 f b X)

theorem sortedClassification177 (old : ((f,b),X) ∈ sixthTable) (sharp : Bool) :
    (sortedCounts f b sharp X).Nonempty ↔
      ∀ p ∈ blocked, p.flags = f → p.pair = b → X < p.bound := by
  obtain ⟨vb,ok,_⟩ := (sixthTable177 _ _ sharp _).mp old
  simpa only [vb,ok,old,true_and] using
    (sortedTable177 f b sharp X).symm.trans (sortedLookup177 f b X)


theorem sortedCensus177 (sharp : Bool) :
    sixthTable.length = 1848 ∧ sortedTable.length = 444 ∧
    sixthTable.length - sortedTable.length = 1404 ∧
    ∀ p ∈ sixthTable, (sortedCounts p.1.1 p.1.2 sharp p.2).Nonempty ↔ p ∈ sortedTable := by
  obtain ⟨_,old,_⟩ := sixthProjection177 sharp
  obtain ⟨_,newer,_⟩ := sortedProjection177 sharp
  refine ⟨old,newer,by omega,?_⟩
  rintro ⟨⟨f,b⟩,X⟩ mem
  obtain ⟨a,b',_⟩ := (sixthTable177 f b sharp X).mp mem
  exact ⟨fun ok => (sortedTable177 f b sharp X).mpr ⟨a,b',ok⟩,
    fun hit => ((sortedTable177 f b sharp X).mp hit).2.2⟩

/-- For the *projection* onto the branch and X, retaining the j=1,
    ell=0 fee already suffices. The witnesses need not be preserved. -/
theorem sortedSingle177 (f : Support) (b : Branch) (sharp : Bool) (X : ℕ) :
    ((f,b),X) ∈ sortedTable ↔ b.valid 35 ∧ retained f b ∧
      ∃ h a Z D L U, Sorted.Single b f h a X Z D L U sharp := by
  constructor
  · intro hit
    obtain ⟨vb,ok,Z,h,a,D,L,U,p⟩ := (sortedTable177 f b sharp X).mp hit
    exact ⟨vb,ok,h,a,Z,D,L,U,Sorted.forget p⟩
  · rintro ⟨vb,ok,h,a,Z,D,L,U,p⟩
    have prior : jointSixth b f h a X Z 177 D L U sharp := by
      obtain ⟨base,z,v,w,t,r,y,u,_⟩ := p
      exact ⟨base,z,v,w,t,r,y,u⟩
    have old := (sixthTable177 f b sharp X).mpr ⟨vb,ok,Z,h,a,D,L,U,prior⟩
    refine (sortedLookup177 _ _ _).mpr ⟨old,?_⟩
    rintro ⟨f',b',y⟩ bad rfl rfl
    exact lt_of_not_ge fun hx => Sorted.impossibleSingle Sorted.allValid bad hx p

/-- The global maximum and its unique supporting branch. -/
theorem sortedMaximum177 (sharp : Bool) :
    (sortedCounts ⟨false,false⟩ ⟨3,3⟩ sharp 20).Nonempty ∧
    ∀ (f : Support) (b : Branch) X, b.valid 35 → retained f b → (sortedCounts f b sharp X).Nonempty →
      X ≤ 20 ∧ (X = 20 → f = ⟨false,false⟩ ∧ b = ⟨3,3⟩) := by
  have sizes : (sortedEnds.all fun p => decide (p.bound ≤ 20 ∧
      (p.bound = 20 → p.flags = ⟨false,false⟩ ∧ p.pair = ⟨3,3⟩))) = true := by decide +kernel
  constructor
  · exact ((sortedRange177 _ _ sharp _).mpr ⟨20,by decide +kernel,le_rfl⟩).2.2
  intro f b X vb ok p
  obtain ⟨hi,mem,le⟩ := (sortedRange177 f b sharp X).mp ⟨vb,ok,p⟩
  obtain ⟨bound,eq⟩ := of_decide_eq_true (List.all_eq_true.mp sizes _ mem)
  change hi ≤ 20 at bound
  exact ⟨le.trans bound,fun h => eq (show hi = 20 by omega)⟩

#print axioms sortedSingle177
#print axioms sortedMaximum177
#print axioms sortedWitness177
#print axioms sortedMinimum177
#print axioms sortedTable177
#print axioms sortedProjection177
#print axioms sortedRange177
#print axioms sortedClassification177
#print axioms sortedCensus177
end Erdos151.Cap21.Paired
