import MaxRegions

/-! The table is a total function with value zero on missing entries.
    Its specification is restricted to the retained branches. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit Erdos151.Cap21.Limit.Maximum
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live
open Layers (Branch branches)
open Fork (Support choices)

/-- Maximum integral bare crossings at support 94, k = 35, peak −20. -/
def maxCrossing (f : Support) (b : Branch) : ℕ :=
  ((points.find? (hit f b)).map Point.bound).getD 0

def bareCounts (f : Support) (b : Branch) (sharp : Bool) : Set ℕ :=
  {X | ∃ h a D L U, jointBare b f h a X 177 D L U sharp}

variable {b : Branch} {f : Support}

theorem optimal (valid : ∀ r ∈ rates, r.proved) (lower : ∀ v ∈ points, v.attained)
    (vb : b.valid 35) (ok : retained f b) (sharp : Bool) :
    IsGreatest (bareCounts f b sharp) (maxCrossing f b) := by
  have test := List.all_eq_true.mp (List.all_eq_true.mp grid.2 f (Fork.mem_choices f))
    b (Layers.mem_branches.mpr vb)
  have iff : positive f b = (points.find? (hit f b)).isSome := by
    rw [beq_iff_eq.mp test]
    exact Bool.eq_iff_iff.mpr (by rw [List.any_eq_true,List.find?_isSome])
  unfold maxCrossing
  cases key : points.find? (hit f b) with
  | none =>
    have dry : dryOnly f b := by
      simp [positive,ok,key] at iff
      exact iff
    obtain ⟨_,D,L,U,_,profile⟩ := bareProfile177 vb ok
    refine ⟨⟨_,_,D,L,U,profile sharp⟩,?_⟩
    rintro X ⟨h,a,D',L',U',joint⟩
    exact (PositiveScreen.forcedZero dry joint).le
  | some v =>
    have hp := List.mem_of_find?_eq_some key
    have flags := List.find?_some key
    simp only [hit,Bool.and_eq_true,beq_iff_eq] at flags
    obtain ⟨rfl,rfl⟩ := flags
    obtain ⟨h,a,D,L,U,_,all⟩ := lower v hp
    refine ⟨⟨h,a,D,L,U,all sharp⟩,?_⟩
    rintro X ⟨_,_,_,_,_,joint⟩
    exact upper valid hp joint

def retainedBranches : List (Support × Branch) :=
  choices.flatMap fun f => ((branches 35).filter (retained f)).map fun b => (f,b)

theorem mem_retained : (f,b) ∈ retainedBranches ↔ b.valid 35 ∧ retained f b := by
  simp [retainedBranches,Layers.mem_branches,Fork.mem_choices]

set_option maxRecDepth 131072
set_option maxHeartbeats 0

theorem maximumGrid177 :
    retainedBranches.length = 122 ∧
    (retainedBranches.all fun t =>
      decide (maxCrossing t.1 t.2 ≤ 35 ∧
        (maxCrossing t.1 t.2 = 35 ↔ t = (⟨false,true⟩,⟨2,2⟩)))) = true ∧
    ((List.range 36).all fun x => retainedBranches.any fun t =>
      decide (maxCrossing t.1 t.2 = x)) = true := by
  decide +kernel

theorem maximumRange177 (vb : b.valid 35) (ok : retained f b) :
    maxCrossing f b ≤ 35 ∧ (maxCrossing f b = 35 ↔ (f,b) = (⟨false,true⟩,⟨2,2⟩)) :=
  of_decide_eq_true (List.all_eq_true.mp maximumGrid177.2.1 (f,b) (mem_retained.mpr ⟨vb,ok⟩))

theorem maximumValues177 (X : ℕ) (hx : X ≤ 35) :
    ∃ (f : Support) (b : Branch), b.valid 35 ∧ retained f b ∧ maxCrossing f b = X := by
  obtain ⟨⟨f,b⟩,mem,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp maximumGrid177.2.2 X
    (List.mem_range.mpr (by omega)))
  exact ⟨f,b,(mem_retained.mp mem).1,(mem_retained.mp mem).2,of_decide_eq_true h⟩

#print axioms optimal
#print axioms maximumGrid177
#print axioms maximumRange177
#print axioms maximumValues177
end Erdos151.Cap21.Paired
