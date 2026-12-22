import order67_lean.exterior41.Exterior41

/-! Degree labels and every numerical guard in Round 13 Gen.cpp's recursion.
The light-edge exclusion tests on the small seeds are a separate input. -/
namespace Erdos151.Order67.R13
open Reduction Exterior41
open scoped Classical

def markSet (Q : Host) (x : V) (k : Nat) : Set67 :=
  fun y => Q.adj x y ∧ k ≤ degree Q y

def forceSet (Q : Host) (x : V) (t : Nat) : Set67 :=
  fun y => Q.adj x y ∧ t < count (fun z => Q.adj x z ∧ Q.adj y z)

def labelLimit (d : Nat) : Int :=
  if d = 12 then 4 else if d = 11 then 12 else if d = 10 then 13 else 15

noncomputable def maskSize (Q : Host) (x : V) : Int :=
  (count (markSet Q x 9) : Int) + count (markSet Q x 10)

noncomputable def labelFloor (Q : Host) (x y : V) : Nat :=
  (if markSet Q x 9 y then 1 else 0) + (if markSet Q x 10 y then 1 else 0)

def labelCost (d w : Nat) : Int :=
  (w : Int) + (if d = 11 then max ((w : Int) - 2) 0 else 0)

/-- The positions already visited may be any subset of the root link.
This avoids choosing a specific numbering of an unlabelled representative. -/
noncomputable def labelSum (Q : Host) (x : V) (U : Set67) : Int :=
  total fun y => keep (U y) (labelCost (degree Q x) (degree Q y - 8))

structure Guards (Q : Host) (x : V) : Prop where
  range : 8 ≤ degree Q x ∧ degree Q x ≤ 12
  subset : ∀ y, markSet Q x 10 y → markSet Q x 9 y
  forcedHeavy : ∀ y, forceSet Q x 4 y → markSet Q x 9 y
  forcedLarge : ∀ y, forceSet Q x 5 y → markSet Q x 10 y
  forcedCount : (count (forceSet Q x 4) : Int) ≤ labelLimit (degree Q x)
  maskCount : maskSize Q x ≤ labelLimit (degree Q x)
  split : ∀ y, Q.adj x y →
    let z := labelFloor Q x y
    z ≤ degree Q y - 8 ∧ degree Q y - 8 ≤ if z = 2 then 4 else z
  visit : ∀ U : Set67, (∀ y, U y → Q.adj x y) →
    labelSum Q x U ≤ labelLimit (degree Q x) ∧
      (degree Q x = 9 → labelSum Q x U = 15 → labelSum Q x U ≤ maskSize Q x)
  finalTen : degree Q x = 10 → labelSum Q x (Q.adj x) = 13 →
    maskSize Q x < labelSum Q x (Q.adj x) →
      labelSum Q x (Q.adj x) - (count (markSet Q x 9) : Int) ≤ 3

variable {Q : Host} {x : V}

theorem mark_count (Q : Host) (x : V) (k : Nat) :
    (count (markSet Q x k) : Int) = neighbours Q (fun y => keep (k ≤ degree Q y) 1) x := by
  rw [← indicator]
  apply total_congr
  intro y
  by_cases e : Q.adj x y <;> simp [keep,markSet,e]

theorem label_total (caps : AllCaps Q) (x : V) :
    labelSum Q x (Q.adj x) = excess Q x +
      if degree Q x = 11 then mult Q x 11 + 2 * mult Q x 12 else 0 := by
  by_cases h : degree Q x = 11
  · rw [if_pos h]
    unfold excess mult
    rw [← neighbours_mul,← neighbours_add,← neighbours_add]
    apply total_congr
    intro y
    by_cases e : Q.adj x y
    · have r := (caps y ⟨x,Q.symm e⟩).range
      dsimp only
      rw [incident_weight e]
      simp only [keep,if_pos e,labelCost,h,if_true]
      split <;> split <;> omega
    · simp [keep,e]
  · rw [if_neg h,Int.add_zero]
    unfold excess
    apply total_congr
    intro y
    by_cases e : Q.adj x y
    · have r := (caps y ⟨x,Q.symm e⟩).range
      rw [incident_weight e]
      simp only [keep,if_pos e,labelCost,if_neg h]
      omega
    · simp [keep,e]

theorem label_subset (Q : Host) (x : V) {U : Set67} (sub : ∀ y, U y → Q.adj x y) :
    labelSum Q x U ≤ labelSum Q x (Q.adj x) := by
  apply total_le
  intro y
  by_cases e : U y
  · simp [keep,e,sub y e]
  · simp only [keep,if_neg e,labelCost]
    split <;> (try split) <;> omega

theorem label_excess (caps : AllCaps Q) (x : V) :
    excess Q x = maskSize Q x + mult Q x 11 + 2 * mult Q x 12 := by
  unfold maskSize excess mult
  rw [mark_count,mark_count,← neighbours_mul,← neighbours_add,← neighbours_add,
    ← neighbours_add]
  apply total_congr
  intro y
  by_cases e : Q.adj x y
  · have r := (caps y ⟨x,Q.symm e⟩).range
    rw [incident_weight e]
    simp only [keep,if_pos e]
    split <;> split <;> split <;> split <;> omega
  · simp [keep,e]

theorem label_large (caps : AllCaps Q) (x : V) :
    (count (markSet Q x 10) : Int) = mult Q x 10 + mult Q x 11 + mult Q x 12 := by
  unfold mult
  rw [mark_count,← neighbours_add,← neighbours_add]
  apply total_congr
  intro y
  by_cases e : Q.adj x y
  · have r := (caps y ⟨x,Q.symm e⟩).range
    simp only [keep,if_pos e]
    split <;> split <;> split <;> split <;> omega
  · simp [keep,e]

theorem label_budget (caps : AllCaps Q) (hx : support Q x) :
    labelSum Q x (Q.adj x) ≤ labelLimit (degree Q x) := by
  rw [label_total caps]
  obtain ⟨⟨lo,hi⟩,a,b,c,d,e⟩ := caps x hx
  have h : degree Q x = 8 ∨ degree Q x = 9 ∨ degree Q x = 10 ∨
      degree Q x = 11 ∨ degree Q x = 12 := by omega
  rcases h with h|h|h|h|h <;> simp [h,labelLimit] <;> omega

theorem guards (caps : AllCaps Q) (hx : support Q x)
    (co : ∀ y, Q.adj x y → count (fun z => Q.adj x z ∧ Q.adj y z) + 4 ≤ degree Q y) :
    Guards Q x := by
  have heavy : ∀ y, forceSet Q x 4 y → markSet Q x 9 y := by
    rintro y ⟨e,h⟩
    have := co y e
    exact ⟨e,by omega⟩
  have budget := label_budget caps hx
  have full := label_total caps x
  have eq := label_excess caps x
  have b := mult_nonneg Q x 11
  have c := mult_nonneg Q x 12
  have masks : maskSize Q x ≤ labelLimit (degree Q x) := by
    split at full <;> omega
  refine ⟨(caps x hx).range,?_,heavy,?_,?_,masks,?_,?_,?_⟩
  · rintro y ⟨e,h⟩
    exact ⟨e,by omega⟩
  · rintro y ⟨e,h⟩
    have := co y e
    exact ⟨e,by omega⟩
  · have := count_mono heavy
    unfold maskSize at masks
    omega
  · intro y e
    have r := (caps y ⟨x,Q.symm e⟩).range
    simp only [labelFloor,markSet,e,true_and]
    split <;> split <;> simp <;> omega
  · intro U sub
    have le := label_subset Q x sub
    refine ⟨Int.le_trans le budget,?_⟩
    intro d tight
    rw [if_neg (by omega : degree Q x ≠ 11)] at full
    have nine := (caps x hx).nine d
    have := nine.2 (by omega)
    omega
  · intro d tight extra
    rw [if_neg (by omega : degree Q x ≠ 11)] at full
    have ten := (caps x hx).ten d
    have := ten.2 (by omega) (by omega)
    have large := label_large caps x
    unfold maskSize at eq
    omega

end Erdos151.Order67.R13
