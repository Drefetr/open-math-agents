import order67_lean.private41.Table

/-! Direct interface to the two exterior quantities in Coverage.md.
This works also for a safe anchor set with bare spokes. -/
namespace Erdos151.Order67.Private41
open Reduction Exterior41

noncomputable def covered (G : Host) (A Y : Set67) : Nat :=
  count (fun y => Y y ∧ 0 < into G A y)

noncomputable def clip (G : Host) (A Y : Set67) : Int :=
  over Y fun y => min 2 (into G A y : Int)

noncomputable def scaled (G : Host) (A Y : Set67) : Int :=
  5 * (covered G A Y : Int) - 2 * count (gather A (markGroup G A Y))

variable {G F : Host} {A Y W : Set67} {j : Nat}

theorem clip_identity (G : Host) (A Y : Set67) :
    clip G A Y = 2 * (covered G A Y : Int) - count (fun y => Y y ∧ into G A y = 1) := by
  unfold clip covered over
  rw [← indicator,← indicator,← total_mul,← total_sub]
  apply total_congr
  intro y
  by_cases h : Y y <;> simp [keep,h]
  split <;> split <;> omega

theorem Packing.cover (p : Packing G F A Y W j) :
    let q := (count Y : Int) - count W
    max q (2*q - bill G A Y) ≤ clip G A Y ∧ 5*q ≤ scaled G A Y := by
  have mono : count (fun y => Y y ∧ into G A y = 1) ≤ covered G A Y :=
    count_mono fun _ h => ⟨h.1,Nat.lt_of_lt_of_eq (by decide : 0 < 1) h.2.symm⟩
  have eq : count Y + j = count W + covered G A Y := p.size
  have := p.half
  have := p.ratio
  have := p.split
  rw [clip_identity]
  unfold bill scaled
  dsimp only
  omega

/-- No common marked centre is required. For the 40 exterior positions
use the actual safe anchor set and the actual inherited colouring. -/
theorem exterior40 (h4 : K4Free G) (cap : Cap G) (n : count Y = 40)
    {c : Paint} (good : Good (inherited G Y) c)
    (safe : Safe G A) (dis : ∀ x, A x → ¬ Y x)
    (room : ∀ x, A x → into G Y x ≤ 5) :
    ∃ W j, Packing G (comparison G Y c good) A Y W j ∧
      max (40 - (count W : Int)) (2 * (40 - (count W : Int)) - bill G A Y) ≤ clip G A Y ∧
      5 * (40 - (count W : Int)) ≤ scaled G A Y := by
  obtain ⟨W,j,p⟩ := pack h4 cap (comparison_ok good) (compare_sub good) safe dis room
  have h := p.cover
  rw [n] at h
  exact ⟨W,j,p,h⟩

end Erdos151.Order67.Private41
