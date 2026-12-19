import order67_lean.reduction.Host

/-! Critical union and numerical transfers. Subtractions in E, e and D are
integer subtractions. No input about the critical minimum degree is needed. -/

namespace Erdos151.Order67.Reduction

open scoped Classical

variable {V : Type} {n : Nat}

/-- R includes all edges of every minimal witness. -/
def critical (G : Graph V) : Graph V where
  adj x y := ∃ Q, Witness G Q ∧ Q.adj x y
  symm := fun ⟨Q,h,e⟩ => ⟨Q,h,Q.symm e⟩
  loopless := fun x ⟨Q,_,e⟩ => Q.loopless x e

def active (G : Graph V) (x : V) : Prop := ∃ y, (critical G).adj x y

theorem critical_sub (G : Graph V) : Sub (critical G) (marked G) := by
  rintro _ _ ⟨Q,h,e⟩
  exact h.1 e

theorem critical_eq {G H : Graph V} (w : ∀ Q, Witness H Q ↔ Witness G Q) :
    critical H = critical G := by
  apply Graph.ext
  · rintro _ _ ⟨Q,h,e⟩
    exact ⟨Q,(w Q).mp h,e⟩
  · rintro _ _ ⟨Q,h,e⟩
    exact ⟨Q,(w Q).mpr h,e⟩

theorem active_eq {G H : Graph V} (w : ∀ Q, Witness H Q ↔ Witness G Q) :
    active H = active G := by
  unfold active
  rw [critical_eq w]

noncomputable section

def total (f : Fin n → Nat) : Nat := ((List.finRange n).map f).sum

theorem total_mono {f g : Fin n → Nat} (h : ∀ v, f v ≤ g v) : total f ≤ total g := by
  unfold total
  induction List.finRange n with
  | nil => exact Nat.le_refl _
  | cons a l ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (h a) ih

def supportSize (G : Graph (Fin n)) := count (active G)

def criticalExcess (G : Graph (Fin n)) : Int :=
  (total (degree (critical G)) : Int) - 8 * (supportSize G : Int)

def potential (G : Graph (Fin n)) : Int := (supportSize G : Int) + criticalExcess G

def inducedExcess (G : Graph (Fin n)) : Int :=
  (total (fun v => if active G v then count (fun u => active G u ∧ (marked G).adj v u)
    else 0) : Int) - 8 * (supportSize G : Int)

def debt (G : Graph (Fin n)) : Int :=
  5 * (supportSize G : Int) - (total (fun v => if active G v then bareDegree G v else 0) : Int)

def bareExcess (G : Graph (Fin n)) : Nat := total (fun v => bareDegree G v - 9)

/-- The quantities a, E and T are unchanged. The induced excess e and debt D
can drop. X can grow. No transfer of a lower bound on reduced X is implied. -/
theorem transfer_counts {G H : Graph (Fin n)}
    (w : ∀ Q, Witness H Q ↔ Witness G Q)
    (b : ∀ ⦃x y⦄, Bare G x y → Bare H x y) (sub : Sub (marked H) (marked G)) :
    supportSize H = supportSize G ∧ criticalExcess H = criticalExcess G ∧
    potential H = potential G ∧ inducedExcess H ≤ inducedExcess G ∧
    debt H ≤ debt G ∧ bareExcess G ≤ bareExcess H := by
  have a : supportSize H = supportSize G := by unfold supportSize; rw [active_eq w]
  have e : criticalExcess H = criticalExcess G := by
    unfold criticalExcess
    rw [critical_eq w,a]
  refine ⟨a,e,by unfold potential; rw [a,e],?_,?_,?_⟩
  · unfold inducedExcess
    rw [a,active_eq w]
    apply Int.sub_le_sub_right
    apply Int.ofNat_le.mpr
    apply total_mono
    intro v
    by_cases hv : active G v
    · simp only [if_pos hv]
      exact count_mono (fun _ h => ⟨h.1,sub h.2⟩)
    · simp only [if_neg hv]; exact Nat.le_refl _
  · unfold debt
    rw [a,active_eq w]
    apply Int.sub_le_sub_left
    apply Int.ofNat_le.mpr
    apply total_mono
    intro v
    by_cases hv : active G v
    · simp only [if_pos hv]; exact bareDegree_mono b v
    · simp only [if_neg hv]; exact Nat.le_refl _
  · exact total_mono (fun v => Nat.sub_le_sub_right (bareDegree_mono b v) 9)

end
end Erdos151.Order67.Reduction
