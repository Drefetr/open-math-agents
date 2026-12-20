import order67_lean.hall27.TenTrial
import order67_lean.hall27.Density

/-! The six-position cell at ten anchors. A failure forces a trial on
six base vertices and sixteen group positions. Every quad hits all six
base vertices, using at least eight incidences. -/
namespace Erdos151.Order67.LocalHall
open Reduction Exterior41

variable {F : Host} {A W I : Set67} {B : V → Set67} {x : V}

theorem density6 (tf : ∀ i j k, ¬ Tri F i j k) (a : SmallAlpha F W 3)
    (n : count W = 6) : 6 ≤ twice (cut F W) := by
  by_cases all : ∀ x, W x → 1 ≤ into F W x
  · have d := mass_degree_floor all
    rw [n] at d
    exact d
  obtain ⟨x,t⟩ := Classical.not_forall.mp all
  obtain ⟨wx,low⟩ := Classical.not_imp.mp t
  have r := rem_count (F := F) wx
  have z : count (remSet F W x) = 5 := by omega
  have d := degree_sum_lower (r := 1) tf (alpha_one tf) (rem_small wx a)
  rw [z] at d
  have le := twice_mono (G := cut F W) (Q := cut F (remSet F W x))
    (fun _ _ e => ⟨e.1,e.2.1.1,e.2.2.1⟩)
  omega

private theorem incidence (h : GroupData F A W B) (d : count A = 10)
    (z : count W = 6) (ax : A x) (n : count (B x) = 4) :
    (∀ y, W y → 0 < into F (B x) y) ∧ 8 ≤ mass F W (B x) := by
  have hit (y) (wy : W y) : 0 < into F (B x) y := by
    apply Classical.byContradiction
    intro no
    have ext := one_group h ax (C := B x) (U := fun i => i = y)
      (fun _ a => a) (fun _ e => e.symm ▸ wy)
      (by rintro _ _ rfl rfl; exact F.loopless _)
      (by
        intro b t bb eqt e
        subst t
        have le : count (fun i => i = b) ≤ into F (B x) y :=
          count_mono fun _ eq => eq.symm ▸ And.intro bb (F.symm e)
        rw [count_singleton] at le
        exact no le)
    rw [count_singleton] at ext
    omega
  have eq : total (fun y => keep (W y) (max 0 ((into F (B x) y : Int) - 1))) =
      mass F W (B x) - count W := by
    rw [mass,← indicator,← total_sub]
    apply total_congr
    intro y
    by_cases wy : W y
    · have := hit y wy
      simp only [keep,if_pos wy]
      omega
    · simp [keep,wy]
  have := full_group_charge h ax (by omega)
  rw [eq] at this
  exact ⟨hit,by omega⟩

/-- The chosen quads alone consume at least two units apiece in the
base's charge budget. -/
private theorem four_charge (trial : Trial F I W B) (q : count I = 4)
    (z : count W = 6)
    (inc : ∀ x, I x → 8 ≤ mass F W (B x)) : twice (cut F W) ≤ 10 := by
  let r := fun x y => keep (I x) (keep (W y) (max 0 ((into F (B x) y : Int) - 1)))
  have lower : (count I : Int)*2 ≤ total (fun x => total (r x)) := by
    rw [← total_keep]
    apply total_le
    intro x
    by_cases ix : I x
    · have l : mass F W (B x) - count W ≤ total (r x) := by
        rw [mass,← indicator,← total_sub]
        apply total_le
        intro y
        by_cases wy : W y <;> simp [r,keep,ix,wy] <;> omega
      have := inc x ix
      rw [keep,if_pos ix]
      omega
    · simp [r,keep,ix]
  have upper : total (fun x => total (r x)) ≤ (count W : Int)*3 - twice (cut F W) := by
    rw [transpose,← total_keep,← mass_self,mass,← total_sub]
    apply total_le
    intro y
    by_cases wy : W y
    · simp only [r,keep,if_pos wy]
      exact trial.charge y (.inl wy)
    · simp [r,keep,wy]
  omega

/-- Precisely the joint four-quad obstruction at n = 6 in fortyTwo.cpp.
F is tested on W and the four groups. No ambient comparison is required. -/
def NoFour : Prop :=
  ∀ {F I W B}, Trial F I W B → count I = 4 → count W = 6 →
    6 ≤ twice (cut F W) → twice (cut F W) ≤ 10 →
    (∀ x, I x → count (B x) = 4) →
    (∀ x, I x → (∀ y, W y → 0 < into F (B x) y) ∧ 8 ≤ mass F W (B x)) → False

theorem six_bound (finite : NoFour) (h : GroupData F A W B)
    (d : count A = 10) (z : count W = 6) : budget A B ≤ 33 := by
  let Q := fun x => A x ∧ count (B x) = 4
  have sum : budget A B ≤ (count A : Int)*3 + count Q := by
    rw [← total_keep,← indicator,← total_add]
    apply total_le
    intro x
    by_cases ax : A x
    · have bound := h.extend (fun i => i = x) (B x) (fun _ e => e.symm ▸ ax)
        (fun y b => .inr ⟨x,rfl,b⟩) (h.indep x ax)
      rw [count_singleton] at bound
      simp only [Q,keep,ax,if_true,true_and]
      split <;> omega
    · simp [Q,keep,ax]
  by_cases enough : 4 ≤ count Q
  · obtain ⟨I,sub,q⟩ := select enough
    have t := trial_of_group h d (I := I) (fun x hx => (sub x hx).1)
    have inc (x) (ix : I x) := incidence h d z (sub x ix).1 (sub x ix).2
    have u := four_charge t q z (fun x ix => (inc x ix).2)
    exact (finite t q z (density6 h.triangleFree t.alpha z) u
      (fun x ix => (sub x ix).2) inc).elim
  · omega

end Erdos151.Order67.LocalHall
