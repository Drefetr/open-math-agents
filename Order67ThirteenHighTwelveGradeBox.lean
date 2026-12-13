import Order67ThirteenHighTwelveRootedLeafCatalog

/-! A grade box covers every physical grade assignment between its lower and upper bounds.
The split keeps equality at the chosen cap and all strictly smaller grades. -/
namespace Erdos151.Order67.RankTwelveProfile
open RankTwelveWord RankTwelveSupport

def gradeLeafAt (j : Fin 142) : RootedLeaf :=
  rootedGradeLeaves[j.val]'(by rw [rooted_grade_leaves_count]; exact j.isLt)

def gradeRootRows (k m : Nat) : Array Nat := nineDirectRows (nineExpectedRows k) m

def ValidGradeTrace (k m : Nat) (g : Fin 13 → Nat) : Prop :=
  ∀ c : Array Nat, (∀ i : Fin 13, g i≤row c i) → ∀ s : List (Fin 13), ∀ i : Fin 13,
    g i≤row (capsAfter (fun a cap => positiveFastRootWindow a cap 3584) (gradeRootRows k m) s c) i

def GradeBoxCovered (k m : Nat) (lo cap : Array Nat) : Prop :=
  ∀ g : Fin 13 → Nat, ValidGradeTrace k m g → (∀ i : Fin 13, row lo i≤g i ∧ g i≤row cap i) →
    ∃ j : Fin 142, let r := gradeLeafAt j
      r.core=k ∧ r.pivot=m ∧ ∀ i : Fin 13, g i≤row r.cap i ∧ (8≤row r.cap i → g i=row r.cap i)

theorem grade_box_reject {k m : Nat} (lo cap : Array Nat) (s : List (Fin 13)) (atLabel : Fin 13)
    (h : row (capsAfter (fun a c => positiveFastRootWindow a c 3584) (gradeRootRows k m) s cap) atLabel < row lo atLabel) :
    GradeBoxCovered k m lo cap := by
  intro g ht hb
  have hu := ht cap (fun i => (hb i).2) s atLabel
  exact (Nat.not_lt_of_ge ((hb atLabel).1.trans hu) h).elim

def replaceGrade (a : Array Nat) (i : Fin 13) (v : Nat) : Array Nat :=
  Array.ofFn (fun j : Fin 13 => if j=i then v else row a j)

private theorem grade_replace_row (a : Array Nat) (i j : Fin 13) (v : Nat) :
    row (replaceGrade a i v) j = if j=i then v else row a j := by
  simp [replaceGrade,row,j.isLt]

theorem grade_box_split {k m : Nat} (lo cap : Array Nat) (i : Fin 13)
    (up : GradeBoxCovered k m (replaceGrade lo i (row cap i)) cap)
    (down : GradeBoxCovered k m lo (replaceGrade cap i (row cap i-1))) : GradeBoxCovered k m lo cap := by
  intro g ht hb
  by_cases he : g i=row cap i
  · apply up g ht
    intro j
    refine ⟨?_,(hb j).2⟩
    rw [grade_replace_row]
    split
    next hj => subst j; exact he.ge
    next => exact (hb j).1
  · apply down g ht
    intro j
    refine ⟨(hb j).1,?_⟩
    rw [grade_replace_row]
    split
    next hj => subst j; have hh := (hb i).2; omega
    next => exact (hb j).2

theorem grade_box_leaf {k m : Nat} (lo cap : Array Nat) (j : Fin 142)
    (hk : (gradeLeafAt j).core=k) (hm : (gradeLeafAt j).pivot=m) (hc : (gradeLeafAt j).cap=cap)
    (hClosed : ∀ i : Fin 13, 8≤row cap i → row cap i≤row lo i) : GradeBoxCovered k m lo cap := by
  intro g _ hb
  refine ⟨j,hk,hm,?_⟩
  intro i
  rw [hc]
  exact ⟨(hb i).2,fun h => Nat.le_antisymm (hb i).2 ((hClosed i h).trans (hb i).1)⟩

def subcubicRootFloor (k m : Nat) : Array Nat := Array.ofFn fun i : Fin 13 =>
  let d := pop13 (row (gradeRootRows k m) i)
  if i=12 then 7+d else max (if (3584 : Nat).testBit i then 8 else 6) d

def subcubicRootCap (k m : Nat) : Array Nat := Array.ofFn fun i : Fin 13 =>
  let d := pop13 (row (gradeRootRows k m) i)
  if (3584 : Nat).testBit i then 8 else min (7+d) (if d<5 then 9 else if d<7 then 10 else 11)

def SubcubicGradeRoot (k m : Nat) : Prop :=
  GradeBoxCovered k m (subcubicRootFloor k m) (subcubicRootCap k m)

def CoveredGradeRoots (roots : List (Nat × Nat)) : Prop :=
  ∀ v ∈ roots, SubcubicGradeRoot v.1 v.2

theorem covered_grade_root_cons (r : Nat × Nat) {rs : List (Nat × Nat)}
    (hr : SubcubicGradeRoot r.1 r.2) (hs : CoveredGradeRoots rs) : CoveredGradeRoots (r::rs) := by
  intro p hp
  rcases List.mem_cons.mp hp with he | hh
  · exact he ▸ hr
  · exact hs p hh

#print axioms covered_grade_root_cons
#print axioms grade_box_reject
#print axioms grade_box_split
#print axioms grade_box_leaf
end Erdos151.Order67.RankTwelveProfile
