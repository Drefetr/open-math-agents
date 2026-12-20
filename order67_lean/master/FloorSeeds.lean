import order67_lean.master.FloorGate
import order67_lean.master.FloorEight

/-! The remaining Ramsey searches have a finite edge interval and a
degree bound depending on the exact edge count. Orders are taken in
increasing order so each erasure uses a smaller comparison already
proved. In the cap-ten cases all cap-nine floors have been obtained. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 ComparisonFloors Weighted27.Ramsey

/-- A strict improvement on the scalar cap-eight row at 30 vertices. -/
def pairRow : List Nat :=
  [0,0,0,0,0,0,0,0,0,1,2,3,4,5,6,7,8,11,14,17,20,25,30,35,40,46,52,58,65,72,81,
   89,98,108,118,129,140,222]

theorem pair_valid : Valid 8 pairRow :=
  replaceFloor validCore8 Sparse.floor8_30 (by decide +kernel)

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
  n29 : Sparse.ExcludeCandidates 9 29 57 57 51 pairRow core7
  n30 : Sparse.ExcludeCandidates 9 30 63 65 58 pairRow core7
  n31 : Sparse.ExcludeCandidates 9 31 71 71 66 pairRow core7
  n32 : Sparse.ExcludeCandidates 9 32 77 78 72 pairRow core7
  n33 : Sparse.ExcludeCandidates 9 33 85 89 79 pairRow core7
  n34 : Sparse.ExcludeCandidates 9 34 96 98 90 pairRow core7
  n37 : Sparse.ExcludeCandidates 10 37 99 100 92 overlapRow pairRow
  n38 : Sparse.ExcludeCandidates 10 38 107 109 101 overlapRow pairRow
  n39 : Sparse.ExcludeCandidates 10 39 117 118 110 overlapRow pairRow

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

theorem sparse_floor {row next : List Nat} {s n lo top before : Nat}
    (h : Sparse.ExcludeCandidates (s+2) n lo top before row next) (r : Valid (s+1) row)
    (p : Valid s next) (old : Floor (s+2) (n-1) before) (base : Floor (s+2) n lo)
    (checks : LowTest 67 row n top = true ∧ LowTest 67 next (n-3) (top-4) = true ∧
      Sparse.gate (s+1) n lo top before row = true) :
    Floor (s+2) n (top+1) :=
  exclude_window (fun _ _ _ l u w => Sparse.gate_closed checks.2.2 r h w l u)
    r p old base ⟨checks.1,checks.2.1⟩

/-- No external catalogue enters the 57-edge floor at order 29. -/
theorem floor29_57 : Floor 9 29 57 :=
  exclude_window (next := core7) (lo := 56)
    (fun _ _ m l u h => by
      have : m = 56 := by omega
      subst m
      exact Sparse.order29 h)
    validCore8 validCore7 (validCore9 28) (validCore9 29) (by decide +kernel)

/-- A 116-edge graph at order 39 would have only two units
of degree deficit. This uses only the two previous comparisons. -/
theorem floor39_117 (nine : Selection32.Nine34) (prev : Floor 10 38 110) :
    Floor 10 39 117 :=
  exclude_window (next := pairRow) (lo := 116)
    (fun _ _ m l u h => by
      have : m = 116 := by omega
      subst m
      apply Sparse.order39 _ h
      intro d lo hi
      have t : d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
      rcases t with rfl|rfl|rfl|rfl <;> decide +kernel)
    (overlap_valid nine) pair_valid prev
      (eraseStep prev (by decide) (by decide)) (by decide +kernel)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

theorem floor_nine (h : FloorSeeds) : Selection32.Nine34 := by
  have a := sparse_floor h.n29 pair_valid validCore7 (validCore9 28) floor29_57
    (by decide +kernel)
  have b := sparse_floor h.n30 pair_valid validCore7 a (validCore9 30) (by decide +kernel)
  have c := sparse_floor h.n31 pair_valid validCore7 b
    (eraseStep b (by decide) (by decide)) (by decide +kernel)
  have d := sparse_floor h.n32 pair_valid validCore7 c (validCore9 32) (by decide +kernel)
  have e := sparse_floor h.n33 pair_valid validCore7 d
    (eraseStep d (by decide) (by decide)) (by decide +kernel)
  have f := sparse_floor h.n34 pair_valid validCore7 e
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
  have a := sparse_floor h.n37 r pair_valid old x (by decide +kernel)
  have b := sparse_floor h.n38 r pair_valid a y (by decide +kernel)
  have c := sparse_floor h.n39 r pair_valid b
    (floor39_117 nine b) (by decide +kernel)
  exact ⟨nine,a,b,c⟩

end Erdos151.Order67.Master
