import order67_lean.selection32.Start
import order67_lean.selection32.Penalty

/-! The alternative price uses the highest k costs. The choice is simultaneous,
including all costs strictly above the threshold and only the required ties. -/

namespace Erdos151.Order67.Selection32
open Reduction Exterior41

private theorem cutoff {H : Set67} (w : V → Nat) {k : Nat} (pos : 1 ≤ k)
    (room : k ≤ count H) (bound : ∀ x, w x ≤ 5) :
    ∃ a, (∃ x, H x ∧ w x = a) ∧ count (fun v => H v ∧ a < w v) < k ∧
      k ≤ count (fun v => H v ∧ a ≤ w v) := by
  let P := fun a => count (fun v => H v ∧ a < w v) < k
  have h : P 5 := by
    unfold P
    rw [count_empty (fun v hv => Nat.not_lt_of_ge (bound v) hv.2)]
    exact pos
  obtain ⟨a,lt,least⟩ := minimise id P 5 h
  have le : k ≤ count (fun v => H v ∧ a ≤ w v) := by
    by_cases ha : a = 0
    · simpa [ha] using room
    apply Nat.le_of_not_lt
    intro bad
    exact least (a-1) (Nat.lt_of_le_of_lt (count_mono
      (fun _ hv => ⟨hv.1,Nat.le_of_pred_lt hv.2⟩)) bad) (show a-1 < a by omega)
  refine ⟨a,?_,lt,le⟩
  apply Classical.byContradiction
  intro no
  have sub : count (fun v => H v ∧ a ≤ w v) ≤ count (fun v => H v ∧ a < w v) :=
    count_mono (fun v hv => ⟨hv.1,Nat.lt_of_le_of_ne hv.2 (fun he => no ⟨v,hv.1,he.symm⟩)⟩)
  exact Nat.not_lt_of_ge (Nat.le_trans le sub) lt

theorem expensive (G : Host) {k : Nat} (pos : 1 ≤ k) (room : k ≤ highCount G) :
    ∃ (a : Nat) (B : Set67), (a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 5) ∧
      count (fun v => highs G v ∧ a < q (j G v)) ≤ k ∧
      k ≤ count (fun v => highs G v ∧ a ≤ q (j G v)) ∧
      (∀ v, B v → highs G v) ∧ count B = k ∧
      (∀ v, B v → a ≤ q (j G v)) ∧ (∀ v, highs G v → a < q (j G v) → B v) ∧
      total (fun v => keep (B v) (q (j G v))) =
        (k : Int) * a + total (fun v => keep (highs G v) ((q (j G v) - a : Nat) : Int)) := by
  let w := fun x => q (j G x)
  obtain ⟨a,⟨x,_,hx⟩,lt,le⟩ := cutoff (H := highs G) w pos room
    (by intro v; unfold w q; repeat first | omega | split)
  have vals : a = 0 ∨ a = 2 ∨ a = 3 ∨ a = 5 := by
    rw [← hx]; unfold w q; repeat first | omega | split
  let A := fun v => highs G v ∧ a < w v
  let E := fun v => highs G v ∧ w v = a
  have overlap : count (fun v => highs G v ∧ a ≤ w v) ≤ count A + count E :=
    count_cover_le (fun v hv => (Nat.eq_or_lt_of_le hv.2).symm.imp
      (fun gt => ⟨hv.1,gt⟩) (fun eq => ⟨hv.1,eq.symm⟩))
  obtain ⟨T,t,nt⟩ := select (P := E) (k := k - count A) (by omega)
  let B := fun v => A v ∨ T v
  have bh : ∀ v, B v → highs G v := fun v hv => hv.elim And.left (fun h => (t v h).1)
  have bl : ∀ v, B v → a ≤ w v :=
    fun v hv => hv.elim (fun gt => Nat.le_of_lt gt.2) (fun h => Nat.le_of_eq (t v h).2.symm)
  have card : count B = k := by
    have low := count_disjoint_le (S := A) (T := T) (U := B)
      (fun _ h => .inl h) (fun _ h => .inr h)
      (fun v h e => Nat.ne_of_lt h.2 (t v e).2.symm)
    have high := count_cover_le (S := A) (T := T) (U := B) (fun _ h => h)
    change count A < k at lt
    omega
  refine ⟨a,B,vals,Nat.le_of_lt lt,le,bh,card,bl,fun _ h h' => .inl ⟨h,h'⟩,?_⟩
  rw [← card,← total_keep,← total_add]
  apply total_congr
  intro v
  by_cases h : B v
  · have := bl v h
    change keep _ (w v) = _ + keep _ ((w v - a : Nat) : Int)
    simp only [keep,h,bh v h,if_true]
    omega
  · have lo : highs G v → w v ≤ a := fun hv => Nat.le_of_not_gt fun gt => h (.inl ⟨hv,gt⟩)
    change keep _ (w v) = _ + keep _ ((w v - a : Nat) : Int)
    by_cases hv : highs G v
    · simp [keep,h,hv,Nat.sub_eq_zero_of_le (lo hv)]
    · simp [keep,h,hv]

end Erdos151.Order67.Selection32
