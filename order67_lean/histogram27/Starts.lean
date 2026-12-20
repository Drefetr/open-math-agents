import order67_lean.histogram27.Row

/-! Exact domain of the outer loops of Weight27.cpp. The fifth coordinate is
determined by the first four. For each triple we start d at the least
nonnegative value meeting the budget, so that no filtering is necessary. -/

namespace Erdos151.Order67.Weighted27

def Start (p : Row) : Prop :=
  p.a+p.b ≤ 13 ∧ p.a+p.b+p.c ≤ 17 ∧ p.size ≤ 40 ∧ 59 ≤ 4*p.a+3*p.b+2*p.c+p.d

instance (p : Row) : Decidable (Start p) := by unfold Start; infer_instance

theorem start_iff_clipped (p : Row) :
    Start p ↔ p.a+p.b ≤ 13 ∧ p.a+p.b+p.c ≤ 17 ∧ p.size ≤ 40 ∧
      p.cost + 4*(40 - p.size) ≤ 101 := by
  unfold Start Row.size Row.cost
  omega

private def stripe (a b c : Nat) : List Row :=
  let lo := 59 - (4*a + 3*b + 2*c)
  (List.range (41 - a - b - c - lo)).map fun i => ⟨a,b,c,lo+i⟩

def startRows : List Row :=
  (List.range 14).flatMap fun a =>
    (List.range (14-a)).flatMap fun b =>
      (List.range (18-a-b)).flatMap fun c => stripe a b c

theorem mem_startRows (p : Row) : p ∈ startRows ↔ Start p := by
  simp only [startRows, stripe, List.mem_flatMap, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,i,hi,rfl⟩
    simp only [Start, Row.size]
    omega
  · intro hp
    let lo := 59 - (4*p.a + 3*p.b + 2*p.c)
    unfold Start Row.size at hp
    refine ⟨p.a,by omega,p.b,by omega,p.c,by omega,p.d - lo,?_,?_⟩
    · unfold lo
      omega
    · change Row.mk _ _ _ (lo + (p.d - lo)) = p
      rw [Nat.add_sub_of_le (show lo ≤ p.d by unfold lo; omega)]

private theorem distinctBlocks {n : Nat} {f : Nat → List Row} (coord : Row → Nat)
    (fixed : ∀ a p, p ∈ f a → coord p = a) (inner : ∀ a, (f a).Nodup) :
    ((List.range n).flatMap f).Nodup := by
  apply List.pairwise_flatMap.mpr
  refine ⟨fun a _ => inner a, List.Pairwise.imp ?_ List.nodup_range⟩
  intro a b ne x hx y hy eq
  subst y
  exact ne ((fixed _ _ hx).symm.trans (fixed _ _ hy))

theorem startRows_nodup : startRows.Nodup := by
  apply distinctBlocks Row.a
  · simp only [List.mem_flatMap, stripe, List.mem_map]
    rintro _ _ ⟨_,_,_,_,_,_,rfl⟩
    rfl
  intro a
  apply distinctBlocks Row.b
  · simp only [List.mem_flatMap, stripe, List.mem_map]
    rintro _ _ ⟨_,_,_,_,rfl⟩
    rfl
  intro b
  apply distinctBlocks Row.c
  · simp only [stripe, List.mem_map]
    rintro _ _ ⟨_,_,rfl⟩
    rfl
  intro c
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ List.nodup_range
  intro i j ne eq
  exact ne (Nat.add_left_cancel (congrArg Row.d eq))

theorem startRows_length : startRows.length = 6575 := by
  simp only [startRows, List.length_flatMap, stripe, List.length_map, List.length_range]
  decide +kernel

/-- Removing the last zero-weight branch loses a genuine starting row. -/
theorem dropped_branch :
    ¬ (∀ p, Start p → p ∈ startRows.filter (fun q => q.a < 13)) := by
  intro complete
  have h := complete ⟨13,0,0,7⟩ (by decide)
  exact (by decide : ¬ decide (13 < 13) = true) (List.mem_filter.mp h).2

/-- At this interior triple the least permissible d is 21. -/
theorem changed_coordinate :
    (⟨2,6,6,21⟩ : Row) ∈ startRows ∧ (⟨2,6,6,20⟩ : Row) ∉ startRows := by
  rw [mem_startRows, mem_startRows]
  decide

-- At the eventual survivor both the cost and the size are tight.
example : Start ⟨0,2,15,23⟩ := by decide
example : ¬ Start ⟨0,2,15,22⟩ := by decide
example : ¬ Start ⟨0,2,15,24⟩ := by decide

end Erdos151.Order67.Weighted27
