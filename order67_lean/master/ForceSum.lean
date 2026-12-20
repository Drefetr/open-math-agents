import order67_lean.master.Ratio
import order67_lean.master.DropBound
import order67_lean.master.ForceRule

/-! Double count live neighbours forced out by a deletion. Degree eight
forces all spokes. Degree nine uses the four-neighbour removal test. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LiveDeletion
open WitnessCore (live)
variable {G : Host} {P : Set67} {x y : V}

def removes (G : Host) (P : Set67) (x y : V) : Prop :=
  live G P y ∧ (marked G).adj x y ∧ ¬ live G (erase P x) y

def NineRemoval (G : Host) : Prop :=
  ∀ P x, live G P x → into (marked G) (live G P) x = 9 →
    4 ≤ count (fun y => live G P y ∧ (marked G).adj x y ∧ ¬ live G (erase P y) x)

noncomputable def forced (G : Host) (P : Set67) (x : V) : Int :=
  count (removes G P x)

theorem force_limits (G : Host) (P : Set67) (x : V) :
    0 ≤ forced G P x ∧ forced G P x ≤ 8 + extra G P x := by
  have le : count (removes G P x) ≤ into (marked G) (live G P) x :=
    count_mono fun _ h => ⟨h.1,h.2.1⟩
  unfold forced extra
  omega

theorem force_size (hx : live G P x) : forced G P x < count (discarded G P x) := by
  exact Int.ofNat_lt.mpr (count_lt (fun _ h => ⟨h.1,h.2.2⟩)
    (discarded_self hx) (fun h => (marked G).loopless x h.2.1))

private theorem eight_removed (k : K4Free G) (deg : into (marked G) (live G P) y = 8)
    (hx : live G P x) (edge : (marked G).adj y x) : ¬ live G (erase P x) y := by
  intro remain
  have lt : degree (inherited G (live G (erase P x))) y < into (marked G) (live G P) y :=
    count_lt (fun _ e => ⟨WitnessCore.live_mono (fun _ h => h.1) e.2.2,e.1⟩)
      ⟨hx,edge⟩ (fun h => (WitnessCore.live_subset h.2.2).2 rfl)
  rw [deg] at lt
  exact Nat.not_lt_of_ge (WitnessCore.live_degree k remain) lt

private theorem force_transpose (G : Host) (P : Set67) :
    Exterior41.total (fun x => keep (live G P x) (forced G P x)) =
      Exterior41.total (fun y => keep (live G P y)
        (count (fun x => live G P x ∧ (marked G).adj y x ∧ ¬ live G (erase P x) y) : Int)) := by
  simp only [forced,← indicator,take_out]
  rw [transpose]
  apply total_congr
  intro y
  apply total_congr
  intro x
  have sym := propext (show (marked G).adj x y ↔ (marked G).adj y x from
    ⟨fun e => (marked G).symm e,fun e => (marked G).symm e⟩)
  by_cases hx : live G P x <;> by_cases hy : live G P y
  · rw [show removes G P x y = (live G P x ∧ (marked G).adj y x ∧ ¬ live G (erase P x) y)
      from by simp [removes,hx,hy,sym]]
    simp [keep,hx,hy]
  all_goals simp [keep,removes,hx,hy]

theorem forced_sum (k : K4Free G) (nine : NineRemoval G) (P : Set67) :
    Exterior41.total (fun x => keep (live G P x) (designated (extra G P x))) ≤
      Exterior41.total (fun x => keep (live G P x) (forced G P x)) := by
  rw [force_transpose]
  apply Exterior41.total_le
  intro y
  by_cases hy : live G P y
  · simp only [keep,if_pos hy]
    unfold extra designated
    by_cases d : into (marked G) (live G P) y = 8
    · rw [if_pos (by omega)]
      have le : into (marked G) (live G P) y ≤
          count (fun x => live G P x ∧ (marked G).adj y x ∧ ¬ live G (erase P x) y) :=
        count_mono fun _ h => ⟨h.1,h.2,eight_removed k d h.1 h.2⟩
      omega
    rw [if_neg (by omega)]
    by_cases q : into (marked G) (live G P) y = 9
    · rw [if_pos (by omega)]
      exact Int.ofNat_le.mpr (nine P y hy q)
    rw [if_neg (by omega)]
    omega
  simp [keep,hy]

end Erdos151.Order67.Master

