import order67_lean.master.FloorWindow

/-! The remaining Ramsey searches have a finite edge interval and a
degree bound depending on the exact edge count. Orders are taken in
increasing order so each erasure uses a smaller comparison already
proved. In the cap-ten cases all cap-nine floors have been obtained. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey

/-- The cap-nine row needed by the three overlap cases. All entries
above 34 in this update follow by one-vertex erasure. -/
def overlapRow : List Nat :=
  [0,0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,9,12,15,18,21,25,30,35,39,45,51,58,66,72,
   79,90,99,105,112,119,128,139,150,162,174,187,220]

theorem overlap_valid (h : Selection32.Nine34) : Valid 9 overlapRow := by
  have a : Floor 9 35 105 := eraseStep h.n34 (by decide) (by decide)
  have b : Floor 9 36 112 := eraseStep a (by decide) (by decide)
  have c : Floor 9 37 119 := eraseStep b (by decide) (by decide)
  have r := replaceFloor validCore9 h.n29 (by decide)
  have r := replaceFloor r h.n30 (by decide)
  have r := replaceFloor r h.n31 (by decide)
  have r := replaceFloor r h.n32 (by decide)
  have r := replaceFloor r h.n33 (by decide)
  have r := replaceFloor r h.n34 (by decide)
  have r := replaceFloor r a (by decide)
  have r := replaceFloor r b (by decide)
  exact replaceFloor r c (by decide)

def ExcludeWindow (s n lo top before : Nat) (row next : List Nat) : Prop :=
  ∀ (F : Host) (P : Set67) (m : Nat), lo ≤ m → m ≤ top →
    FloorWindow F P s n m before row next → False

/-- In order, the arguments after the cap and order are the minimum
and maximum edge counts and the previous order's lower bound. -/
structure FloorSeeds : Prop where
  n29 : ExcludeWindow 9 29 56 57 51 core8 core7
  n30 : ExcludeWindow 9 30 63 65 58 core8 core7
  n31 : ExcludeWindow 9 31 71 71 66 core8 core7
  n32 : ExcludeWindow 9 32 77 78 72 core8 core7
  n33 : ExcludeWindow 9 33 85 89 79 core8 core7
  n34 : ExcludeWindow 9 34 96 98 90 core8 core7
  n37 : ExcludeWindow 10 37 99 100 92 overlapRow core8
  n38 : ExcludeWindow 10 38 107 109 101 overlapRow core8
  n39 : ExcludeWindow 10 39 116 118 110 overlapRow core8

theorem exclude_window {row next : List Nat} {s n lo top before : Nat}
    (h : ExcludeWindow (s+2) n lo top before row next) (r : Valid (s+1) row)
    (p : Valid s next) (old : Floor (s+2) (n-1) before) (base : Floor (s+2) n lo)
    (checks : LowTest 67 row n top = true ∧ LowTest 67 next (n-3) (top-4) = true) :
    Floor (s+2) n (top+1) := by
  intro F tf P cap sz
  obtain ⟨H,core,le⟩ := floor_minimise tf cap
  have lb := base H core.triangleFree P core.bound sz
  have em := mass_edges H P
  let m := (edges (cut H P)).toNat
  have eq : mass H P P = 2*(m : Int) := by unfold m; omega
  apply Classical.byContradiction
  intro no
  exact h H P m (by omega) (by omega)
    (floor_window core sz eq old r p (by omega) checks.1 checks.2)

theorem floor_nine (h : FloorSeeds) : Selection32.Nine34 := by
  have a := exclude_window h.n29 validCore8 validCore7 (validCore9 28) (validCore9 29)
    (by decide +kernel)
  have b := exclude_window h.n30 validCore8 validCore7 a (validCore9 30) (by decide +kernel)
  have c := exclude_window h.n31 validCore8 validCore7 b
    (eraseStep b (by decide) (by decide)) (by decide +kernel)
  have d := exclude_window h.n32 validCore8 validCore7 c (validCore9 32) (by decide +kernel)
  have e := exclude_window h.n33 validCore8 validCore7 d
    (eraseStep d (by decide) (by decide)) (by decide +kernel)
  have f := exclude_window h.n34 validCore8 validCore7 e
    (eraseStep e (by decide) (by decide)) (by decide +kernel)
  exact ⟨a,b,c,d,e,f⟩

theorem comparisonSeeds (h : FloorSeeds) : Selection32.Nine34 ∧ Ten := by
  have nine := floor_nine h
  have r := overlap_valid nine
  have old : Floor 10 36 92 :=
    step (a := 3) (c := 76) limitCore9 r (by decide +kernel)
  have x : Floor 10 37 99 :=
    step (a := 5) (c := 72) limitCore9 r (by decide +kernel)
  have y : Floor 10 38 107 :=
    step (a := 4) (c := 84) limitCore9 r (by decide +kernel)
  have a := exclude_window h.n37 r validCore8 old x (by decide +kernel)
  have b := exclude_window h.n38 r validCore8 a y (by decide +kernel)
  have c := exclude_window h.n39 r validCore8 b
    (eraseStep b (by decide) (by decide)) (by decide +kernel)
  exact ⟨nine,a,b,c⟩

end Erdos151.Order67.Master
