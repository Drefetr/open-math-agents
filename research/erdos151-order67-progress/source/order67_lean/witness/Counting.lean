import order67_lean.witness.Restriction

/-! The counting argument separates the order of one witness, the union of all
witness supports, and the number of lows. All labels refer to the same G. -/

namespace Erdos151.Order67.WitnessCore

open Erdos151.Order67.Reduction

variable {n q : Nat} {G Q : Graph (Fin n)} {v : Fin n} {S : Fin n → Prop}

/-- N, not the union size a = Reduction.supportSize G. -/
noncomputable def order (Q : Graph (Fin n)) := count (support Q)

/-- A floor on each individual witness of the specified host. -/
def OrderFloor (G : Graph (Fin n)) (q : Nat) : Prop :=
  ∀ Q, Witness G Q → q ≤ order Q

def LowSupport (G : Graph (Fin n)) : Prop :=
  ∀ Q, Witness G Q → ∀ v, support Q v → bareDegree G v ≤ 5

noncomputable def lowsIn (G : Graph (Fin n)) (S : Fin n → Prop) :=
  count (fun v => S v ∧ bareDegree G v ≤ 5)

/-- Applies directly to the witness equivalence in Reduction.reduce67. -/
theorem orderFloor_iff_of_witness_iff {H : Graph (Fin n)}
    (eq : ∀ Q, Witness H Q ↔ Witness G Q) : OrderFloor H q ↔ OrderFloor G q :=
  ⟨fun f Q w => f Q ((eq Q).mpr w),fun f Q w => f Q ((eq Q).mp w)⟩

theorem support_iff_degree_pos : support Q v ↔ 0 < degree Q v := by
  constructor
  · rintro ⟨y,e⟩
    have h := count_mono (S := fun i => i = y) (T := Q.adj v)
      (fun _ eq => eq.symm ▸ e)
    rw [count_singleton] at h
    exact h
  · intro pos
    apply Classical.byContradiction
    intro none
    have zero : degree Q v = 0 := count_empty (fun y e => none ⟨y,e⟩)
    omega

theorem order_le_supportSize (w : Witness G Q) : order Q ≤ supportSize G :=
  count_mono (fun _ h => support_sub_active w h)

theorem active_low_of (low : LowSupport G) (h : active G v) : bareDegree G v ≤ 5 := by
  obtain ⟨Q,w,hv⟩ := active_iff.mp h
  exact low Q w v hv

theorem supportSize_add_highCount_of (low : LowSupport G) :
    supportSize G + highCount G ≤ n := by
  refine Nat.le_trans ?_ (Nat.le_of_eq (count_all n))
  exact count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
    (fun _ h high => Nat.not_lt_of_ge (active_low_of low h) high)

theorem order_le_lowsIn (low : LowSupport G) (w : Witness G Q) (s : Supported Q S) :
    order Q ≤ lowsIn G S :=
  count_mono (fun x h => ⟨s x h,low Q w x h⟩)

/-- This version needs just one witness meeting the stated order bound. -/
theorem add_highCount_of_witness (low : LowSupport G) (w : Witness G Q)
    (bound : q ≤ order Q) : q + highCount G ≤ n := by
  have := order_le_supportSize w
  have := supportSize_add_highCount_of low
  omega

theorem colourable_of_few_lows_of (low : LowSupport G) (floor : OrderFloor G q)
    (few : lowsIn G S < q) : Colourable (inherited G S) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨Q,w,s⟩ := noncolourable_inherited_iff.mp bad
  exact Nat.not_le_of_lt few (Nat.le_trans (floor Q w) (order_le_lowsIn low w s))

/-- If all available active positions are needed, losing any one is terminal. -/
theorem terminal_of_tight_floor (floor : OrderFloor G q) (tight : supportSize G ≤ q)
    (hv : active G v) : Colourable (inherited G (fun x => x ≠ v)) := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨Q,w,s⟩ := noncolourable_inherited_iff.mp bad
  have lt : order Q < supportSize G :=
    count_lt (fun _ h => support_sub_active w h) hv (fun h => s v h rfl)
  have := floor Q w
  omega

end Erdos151.Order67.WitnessCore
