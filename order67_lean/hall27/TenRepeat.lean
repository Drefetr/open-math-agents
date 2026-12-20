import order67_lean.hall27.Charge

/-! Deleting one hit from a repeated position saves one unit of charge. -/

namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {F : Host} {W R : Set67}

theorem repeat_charge
    (repeatHit : ∀ T : Set67, (∀ t, T t → R t) → count T = 3 →
      ∃ y, W y ∧ 2 ≤ into F T y) :
    max 1 (count R : Int) ≤ 2 +
      total (fun y => keep (W y) (max 0 ((into F R y : Int) - 1))) := by
  let cost := fun (U : Set67) t => keep (W t) (max 0 ((into F U t : Int) - 1))
  suffices ∀ n : Nat, ∀ U : Set67, (∀ t, U t → R t) → count U = n →
      max 1 (n : Int) ≤ 2 + total (cost U) from this _ R (fun _ e => e) rfl
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro U sub size
    by_cases few : n ≤ 2
    · have nonneg : total (fun _ => (0 : Int)) ≤ total (cost U) := by
        apply total_le
        intro t
        unfold cost keep
        split <;> omega
      rw [total_zero] at nonneg
      omega
    obtain ⟨T,tu,three⟩ := select (P := U) (k := 3) (by omega)
    obtain ⟨y,wy,many⟩ := repeatHit T (fun t a => sub t (tu t a)) three
    have manyU : 2 ≤ into F U y :=
      Nat.le_trans many (count_mono fun t e => ⟨tu t e.1,e.2⟩)
    have hit : ∃ t, U t ∧ F.adj y t := by
      apply Classical.byContradiction
      intro none
      have : into F U y = 0 := count_empty fun t e => none ⟨t,e⟩
      omega
    obtain ⟨v,uv,e⟩ := hit
    let V' := fun t => U t ∧ t ≠ v
    have lt : count V' < count U := count_lt (fun _ a => a.1) uv (fun a => a.2 rfl)
    have le := count_cover_le (S := V') (T := fun t => t = v) (U := U)
      (fun t a => (Classical.em (t = v)).symm.imp_left (fun ne => ⟨a,ne⟩))
    rw [count_singleton] at le
    have less : into F V' y < into F U y :=
      count_lt (v := v) (fun _ a => ⟨a.1.1,a.2⟩) ⟨uv,e⟩ (fun a => a.1.2 rfl)
    have save : total (cost V') + (count (fun t => t = y) : Int) ≤ total (cost U) := by
      rw [← indicator,← total_add]
      apply total_le
      intro t
      by_cases eq : t = y
      · subst t
        simp only [cost,keep,if_pos wy,if_true]
        omega
      have mono : into F V' t ≤ into F U t := count_mono (fun _ a => ⟨a.1.1,a.2⟩)
      by_cases wt : W t <;> simp [cost,keep,eq,wt] <;> omega
    rw [count_singleton] at save
    have prev := ih (count V') (by omega) V' (fun t a => sub t a.1) rfl
    omega

end Erdos151.Order67.LocalHall
