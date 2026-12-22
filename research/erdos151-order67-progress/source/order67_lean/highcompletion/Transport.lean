import order67_lean.highcompletion.HighCompletion

/-! All restrictions and witness labels are inherited from a single ambient host. -/
namespace Erdos151.Order67.HighCompletion
open Reduction Exterior41

variable {G H : Host}

/-- The two conventions for induced excess agree. Each edge of J contributes twice. -/
theorem induced_eq_exc (k : K4Free G) : inducedExcess G = Lower33.exc (Lower33.J G) := by
  classical
  have row (v : V) :
      (if active G v then count (fun u => active G u ∧ (marked G).adj v u) else 0) =
        count ((Lower33.J G).adj v) := by
    by_cases a : active G v
    · rw [if_pos a]
      apply congrArg count
      funext u
      exact propext ⟨fun h => ⟨h.2, a, h.1⟩, fun h => ⟨h.2.2, h.1⟩⟩
    · rw [if_neg a]
      exact (count_empty (fun _ h => a h.2.1)).symm
  unfold inducedExcess Lower33.exc
  rw [funext row, Lower33.orderJ k]
  rfl

/-- Count a crossing mark only from its active endpoint. -/
noncomputable def crossing (G : Host) : Int :=
  pairs fun i j => active G i ∧ ¬ active G j ∧ (marked G).adj i j

namespace Extension

theorem witness_iff (s : Extension G H) (Q : Host) : Witness H Q ↔ Witness G Q :=
  s.path.fills.witness_iff Q

theorem active_eq (s : Extension G H) : active H = active G :=
  Reduction.active_eq s.witness_iff

theorem supportSize_eq (s : Extension G H) : supportSize H = supportSize G :=
  congrArg count s.active_eq

theorem inherited_eq (s : Extension G H) (S : Set67) : inherited H S = inherited G S :=
  congrArg (fun F => cut F S) s.marked_eq

theorem live_eq (s : Extension G H) (S : Set67) : WitnessCore.live H S = WitnessCore.live G S := by
  funext v
  simp only [WitnessCore.live, s.witness_iff]

theorem J_eq (s : Extension G H) : Lower33.J H = Lower33.J G := by
  unfold Lower33.J
  rw [s.active_eq]
  exact s.inherited_eq _

theorem exc_eq (s : Extension G H) : Lower33.exc (Lower33.J H) = Lower33.exc (Lower33.J G) :=
  congrArg Lower33.exc s.J_eq

theorem inducedExcess_eq (s : Extension G H) : inducedExcess H = inducedExcess G := by
  rw [induced_eq_exc s.k4, induced_eq_exc (s.k4.mono s.sub), s.exc_eq]

theorem crossing_eq (s : Extension G H) : crossing H = crossing G := by
  unfold crossing
  rw [s.active_eq, s.marked_eq]

theorem fullExcess_eq (s : Extension G H) :
    Lower33.exc (Lower33.J H) + crossing H = Lower33.exc (Lower33.J G) + crossing G := by
  rw [s.exc_eq, s.crossing_eq]

theorem active_low (s : Extension G H) {v : V} (a : active G v) : ¬ high G v := by
  rw [← s.high_eq]
  exact Nat.not_lt_of_ge (WitnessCore.active_low s.k4 s.cap (s.active_eq.symm ▸ a))

theorem debt_eq (s : Extension G H) : debt H = debt G := by
  unfold debt
  rw [s.supportSize_eq, s.active_eq]
  congr 3
  funext v
  by_cases a : active G v
  · rw [s.low_bareDegree (s.active_low a)]
  · simp only [if_neg a]

theorem orderFloor_iff (s : Extension G H) (q : Nat) :
    WitnessCore.OrderFloor H q ↔ WitnessCore.OrderFloor G q :=
  WitnessCore.orderFloor_iff_of_witness_iff s.witness_iff

theorem rankBound_iff (s : Extension G H) : Lower33.RankBound H ↔ Lower33.RankBound G := by
  simp only [Lower33.RankBound, s.witness_iff]

end Extension

/-- Choose H before instantiating the row index. Any additional inputs to the
row proof must be supplied for that same H or transported by the extension. -/
theorem simultaneous {ι : Sort u} (G : Host) (k : K4Free G) (c : Cap G)
    (bad : ¬ Colourable (marked G)) (row : Host → ι → Prop)
    (build : ∀ H : Host, Extension G H → ¬ Colourable (marked H) → ∀ i, row H i) :
    ∃ H : Host, Extension G H ∧ ¬ Colourable (marked H) ∧ ∀ i, row H i := by
  obtain ⟨H, s⟩ := completeHigh G k c
  exact ⟨H, s, s.noncolourable bad, build H s (s.noncolourable bad)⟩

theorem excludeAt {h : Nat}
    (exclude : ∀ H : Host, K4Free H → Cap H → ¬ Colourable (marked H) →
      HighClosed H → highCount H = h → False)
    (G : Host) (k : K4Free G) (c : Cap G) (bad : ¬ Colourable (marked G))
    (eq : highCount G = h) : False := by
  obtain ⟨H, s⟩ := completeHigh G k c
  exact exclude H s.k4 s.cap (s.noncolourable bad) s.closed (s.highCount_eq.trans eq)

/-- The conditional lower premise of Threshold.combine, with no interval assumption on G. -/
theorem lower33_of_cases
    (small : ∀ G : Host, K4Free G → Cap G → highCount G ≤ 25 → False)
    (middle : ∀ H : Host, K4Free H → Cap H → ¬ Colourable (marked H) →
      HighClosed H → 26 ≤ highCount H → highCount H ≤ 32 → False)
    (G : Host) (k : K4Free G) (c : Cap G) (bad : ¬ Colourable (marked G)) :
    33 ≤ highCount G := by
  have lo : 26 ≤ highCount G := Nat.lt_of_not_ge (small G k c)
  apply Nat.le_of_not_gt
  intro lt
  apply excludeAt (h := highCount G) _ G k c bad rfl
  intro H kH cH badH closed eq
  exact middle H kH cH badH closed (by omega) (by omega)

end Erdos151.Order67.HighCompletion
