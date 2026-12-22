import order67_lean.master.SmallScreenTenTest

/-! The fifty unresolved branch clauses reduce to twenty-nine up to
permutations of the ten positions. No permutation of the host is needed. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerDensity

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def tenReps : List (List Nat × List Nat) := [
  ([184, 448, 448, 769, 769, 321, 550, 519, 62, 216], [0, 3]),
  ([184, 448, 448, 769, 769, 65, 550, 519, 30, 216], [0, 7]),
  ([88, 448, 896, 417, 417, 536, 515, 30, 30, 100], [0, 3]),
  ([88, 448, 896, 289, 417, 536, 515, 22, 30, 100], [0, 4]),
  ([92, 480, 897, 897, 417, 530, 515, 30, 30, 108], [0, 2]),
  ([600, 224, 896, 417, 417, 538, 259, 30, 92, 37], [0, 6]),
  ([592, 224, 896, 416, 417, 538, 259, 30, 92, 37], [4, 5]),
  ([592, 224, 896, 384, 417, 530, 259, 30, 92, 37], [1, 7]),
  ([592, 224, 896, 416, 385, 522, 259, 30, 92, 37], [1, 7]),
  ([592, 224, 896, 288, 417, 538, 259, 22, 92, 37], [1, 5]),
  ([592, 224, 896, 416, 289, 538, 259, 14, 92, 37], [1, 5]),
  ([592, 224, 896, 896, 417, 530, 259, 30, 92, 45], [4, 7]),
  ([592, 224, 768, 896, 417, 530, 259, 26, 92, 45], [0, 4]),
  ([592, 224, 896, 896, 289, 530, 259, 14, 92, 45], [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]),
  ([92, 224, 385, 545, 161, 282, 771, 534, 100, 200], [0, 2]),
  ([88, 224, 384, 545, 161, 282, 771, 534, 100, 200], [1, 7]),
  ([216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4]),
  ([208, 480, 480, 800, 801, 30, 519, 519, 30, 216], [4, 5]),
  ([208, 480, 480, 800, 801, 30, 519, 519, 30, 216], [0, 1, 2, 3, 5, 6, 7, 8]),
  ([208, 448, 480, 800, 801, 28, 519, 519, 30, 216], [2, 6]),
  ([208, 448, 480, 800, 801, 28, 519, 519, 30, 216], [4, 8]),
  ([208, 448, 480, 768, 801, 20, 519, 519, 30, 216], [2, 6]),
  ([144, 448, 480, 800, 801, 28, 518, 519, 30, 216], [2, 7]),
  ([144, 448, 224, 800, 801, 28, 518, 519, 26, 216], [1, 7]),
  ([208, 448, 224, 800, 801, 28, 519, 519, 26, 216], [4, 9]),
  ([208, 448, 224, 800, 289, 28, 519, 519, 26, 200], [0, 6]),
  ([208, 480, 480, 768, 801, 22, 519, 519, 30, 216], [1, 8]),
  ([208, 480, 480, 768, 801, 22, 519, 519, 30, 216], [4, 8]),
  ([208, 480, 480, 800, 289, 30, 519, 519, 30, 200], [0, 6])]

private structure Move where
  rows : List Nat
  source : List Nat
  target : List Nat
  perm : Nat
  inverse : Nat

private def moves : List Move := [
  ⟨[88, 448, 896, 417, 417, 536, 515, 30, 30, 100], [0, 3], [1, 7], 636563780865, 636563780865⟩,
  ⟨[600, 224, 896, 417, 417, 538, 259, 30, 92, 37], [0, 6], [0, 9], 435830403360, 435830403360⟩,
  ⟨[600, 224, 896, 417, 417, 538, 259, 30, 92, 37], [0, 6], [1, 5], 650704597605, 650704597605⟩,
  ⟨[92, 224, 385, 545, 161, 282, 771, 534, 100, 200], [0, 2], [0, 3], 589860971280, 589860971280⟩,
  ⟨[216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4], [1, 5, 8], 156602226945, 156602226945⟩,
  ⟨[216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4], [1, 6, 7], 178325513265, 580951087365⟩,
  ⟨[216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4], [2, 5, 8], 87882750210, 156602224785⟩,
  ⟨[216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4], [2, 6, 7], 109606036530, 580951085205⟩,
  ⟨[216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4], [0, 3, 9], 307180929555, 307180929555⟩,
  ⟨[216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4], [3, 5, 8], 285885355875, 498773592150⟩,
  ⟨[216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4], [0, 4, 9], 238461452820, 307180376595⟩,
  ⟨[216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4], [4, 5, 8], 217165879140, 498773039190⟩,
  ⟨[216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4], [1, 2, 5], 580951087365, 178325513265⟩,
  ⟨[216, 480, 480, 801, 801, 30, 519, 519, 30, 216], [0, 3, 4], [1, 2, 8], 374792657160, 139680244785⟩,
  ⟨[208, 480, 480, 800, 801, 30, 519, 519, 30, 216], [4, 5], [4, 8], 641938502160, 641938502160⟩,
  ⟨[208, 480, 480, 800, 801, 30, 519, 519, 30, 216], [4, 5], [6, 9], 307180929555, 307180929555⟩,
  ⟨[208, 480, 480, 800, 801, 30, 519, 519, 30, 216], [4, 5], [7, 9], 302887010835, 306425954835⟩,
  ⟨[208, 480, 480, 768, 801, 22, 519, 519, 30, 216], [4, 8], [4, 9], 588964444005, 588964444005⟩,
  ⟨[208, 480, 480, 800, 289, 30, 519, 519, 30, 200], [0, 6], [0, 7], 654568600080, 654568600080⟩,
  ⟨[208, 480, 480, 800, 289, 30, 519, 519, 30, 200], [0, 6], [3, 5], 307180929555, 307180929555⟩,
  ⟨[208, 480, 480, 800, 289, 30, 519, 519, 30, 200], [0, 6], [4, 5], 238460899860, 238460899860⟩]

private def unpack {n : Nat} (p : Nat) (i : Fin n) : Fin n :=
  ⟨(p >>> (4*i.val)) % 16 % n, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private def Move.ok (z : Move) : Bool :=
  let f := unpack (n := z.rows.length) z.perm
  let g := unpack (n := z.rows.length) z.inverse
  tenReps.contains (z.rows,z.source) && (List.finRange z.rows.length).all fun i =>
    g (f i) == i && f (g i) == i &&
      (!z.source.contains i.val || z.target.contains (f i).val) &&
      (List.finRange z.rows.length).all fun j =>
        (z.rows.get i).testBit j.val == (z.rows.get (f i)).testBit (f j).val

private theorem moves_ok : moves.all Move.ok = true := by decide +kernel

private theorem moves_cover : tenBranches.all (fun p => p.rest.all fun t =>
    tenReps.contains (p.rows,t) || moves.any fun z => z.rows == p.rows && z.target == t) =
    true := by decide +kernel

/-- Twenty-six pair clauses and one clause each of sizes 3, 8 and 10. -/
def OrbitScreens (Q : Host) : Prop :=
  ∀ v, degree Q v = 10 → ∀ rows h, (rows,h) ∈ tenReps → ∀ a : Ten.Frame Q v rows,
    ∃ i : Fin rows.length, i.val ∈ h ∧ 9 ≤ degree Q (a.f i)

theorem ten_reps_count : tenReps.length = 29 ∧
    (tenReps.map (fun t => t.2.length)).count 2 = 26 := by decide +kernel

variable {Q : Host} {v : V}

private theorem move_screen (input : OrbitScreens Q) (dv : degree Q v = 10) {z : Move}
    (hz : z ∈ moves) (a : Ten.Frame Q v z.rows) :
    ∃ i : Fin z.rows.length, i.val ∈ z.target ∧ 9 ≤ degree Q (a.f i) := by
  have check := List.all_eq_true.mp moves_ok z hz
  unfold Move.ok at check
  rw [Bool.and_eq_true,List.contains_iff_mem] at check
  let f := unpack (n := z.rows.length) z.perm
  let g := unpack (n := z.rows.length) z.inverse
  have all i := List.all_eq_true.mp check.2 i (List.mem_finRange _)
  simp only [Bool.and_eq_true,beq_iff_eq] at all
  have left : Function.LeftInverse g f := fun i => (all i).1.1.1
  have right : Function.RightInverse g f := fun i => (all i).1.1.2
  have onto (y) (e : Q.adj v y) : ∃ i, a.f (f i) = y := by
    obtain ⟨j,rfl⟩ := a.onto _ e
    exact ⟨g j,congrArg a.f (right j)⟩
  let frame : Ten.Frame Q v z.rows :=
    ⟨a.f ∘ f,fun h => left.injective (a.inj h),fun _ => a.adj _,onto,fun i j => by
      rw [beq_iff_eq.mp (List.all_eq_true.mp (all i).2 j (List.mem_finRange _))]
      exact a.row _ _⟩
  obtain ⟨i,hi,big⟩ := input v dv z.rows z.source check.1 frame
  refine ⟨f i,?_,big⟩
  have hit := (all i).1.2
  simpa [hi,f] using hit

theorem orbit_screens (input : OrbitScreens Q) : BranchScreens Q := by
  intro v dv p hp a t ht
  have covered := List.all_eq_true.mp (List.all_eq_true.mp moves_cover p hp) t ht
  rw [Bool.or_eq_true,List.contains_iff_mem] at covered
  rcases covered with direct|step
  · exact input v dv p.rows t direct a
  obtain ⟨z,hz,eq⟩ := List.any_eq_true.mp step
  simp only [Bool.and_eq_true,beq_iff_eq] at eq
  revert a
  rw [← eq.1,← eq.2]
  exact move_screen input dv hz

end Erdos151.Order67.Master
