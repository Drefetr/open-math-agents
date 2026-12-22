import order67_lean.lower33.Lower33

/-! Fixed-count completion on the original vertex labels. -/
namespace Erdos151.Order67.HighCompletion
open Reduction Exterior41

variable {G H : Host} {x y v : V}

/-- Only gaps with both endpoints high are closed. -/
def HighClosed (H : Host) : Prop :=
  ∀ x y, high H x → high H y → ¬ Gap H x y

theorem highClosed_iff : HighClosed H ↔
    ∀ x y, high H x → high H y → x ≠ y → ¬ H.adj x y → Common H x y :=
  ⟨fun c i j hi hj ne miss => Classical.byContradiction fun apart =>
      c i j hi hj ⟨ne, miss, apart⟩,
   fun f i j hi hj p => p.apart (f i j hi hj p.ne p.missing)⟩

theorem HighClosed.common (c : HighClosed H) (hx : high H x) (hy : high H y)
    (ne : x ≠ y) (miss : ¬ H.adj x y) : ∃ z, H.adj x z ∧ H.adj y z :=
  common_iff.mp (highClosed_iff.mp c x y hx hy ne miss)

theorem HighClosed.bare_iff (c : HighClosed H) (hx : high H x) (hy : high H y)
    (ne : x ≠ y) : Bare H x y ↔ ¬ Common H x y :=
  ⟨fun b => b.2, fun apart =>
    ⟨Classical.byContradiction fun miss => c x y hx hy ⟨ne, miss, apart⟩, apart⟩⟩

theorem HighClosed.alternative (c : HighClosed H) (hx : high H x) (hy : high H y)
    (ne : x ≠ y) : Bare H x y ∨ Common H x y := by
  rw [c.bare_iff hx hy ne]
  exact (Classical.em _).symm

/-- Freeze eligibility at the initial host. Gaps are tested at the current host. -/
inductive Reach (G : Host) : Host → Prop
  | start : Reach G G
  | step {J : Host} {i j : V} (prev : Reach G J)
      (hi : high G i) (hj : high G j) (p : Gap J i j) : Reach G p.fill

/-- The measure counts ordered nonedges. The strict increase uses unordered edges. -/
theorem step_strict (p : Gap G x y) :
    x ≠ y ∧ edges G < edges p.fill ∧ missingPairs p.fill < missingPairs G := by
  refine ⟨p.ne, ?_, p.fill_decreases⟩
  have lt : twice G < twice p.fill :=
    Int.ofNat_lt.mpr (pairs_lt (fun _ _ e => p.sub_fill e) p.fill_bare.1 p.missing)
  rw [twice_edges, twice_edges] at lt
  omega

namespace Reach

theorem fills (r : Reach G H) : FillTo G H := by
  induction r with
  | start => exact .start
  | step _ _ _ p ih => exact ih.step p

theorem k4free (r : Reach G H) (k : K4Free G) : K4Free H := by
  induction r with
  | start => exact k
  | step _ _ _ p ih => exact p.fill_k4free ih

/-- This also excludes an unrestricted fill at a low endpoint, even after many steps. -/
theorem new_edge (r : Reach G H) (e : H.adj x y) (miss : ¬ G.adj x y) :
    high G x ∧ high G y ∧ Bare H x y := by
  induction r with
  | start => exact (miss e).elim
  | step _ hi hj p ih =>
    rcases e with old | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨a, b, bare⟩ := ih old
      exact ⟨a, b, p.keep_bare bare⟩
    · exact ⟨hi, hj, p.fill_bare⟩
    · refine ⟨hj, hi, p.fill.symm p.fill_bare.1, ?_⟩
      exact fun ⟨z, a, b⟩ => p.fill_bare.2 ⟨z, b, a⟩

theorem low_adj (r : Reach G H) (lo : ¬ high G v) : H.adj v = G.adj v := by
  funext u
  exact propext ⟨fun e => Classical.byContradiction fun miss =>
    lo (r.new_edge e miss).1, fun e => r.fills.sub e⟩

theorem low_bare (r : Reach G H) (lo : ¬ high G v) : Bare H v = Bare G v := by
  funext u
  apply propext
  refine ⟨fun b => ⟨?_, ?_⟩, fun b => r.fills.bare b⟩
  · rw [← r.low_adj lo]
    exact b.1
  · exact fun ⟨z, a, d⟩ => b.2 ⟨z, r.fills.sub a, r.fills.sub d⟩

theorem high_eq (r : Reach G H) : high H = high G := by
  funext u
  apply propext
  refine ⟨fun h => Classical.byContradiction fun lo => lo ?_,
    fun h => high_mono (fun _ _ b => r.fills.bare b) h⟩
  unfold high bareDegree at h ⊢
  rw [r.low_bare lo] at h
  exact h

end Reach

/-- All premises for a fixed-count argument refer to the same extension H. -/
structure Extension (G H : Host) : Prop where
  path : Reach G H
  sub : Sub G H
  bare : ∀ ⦃x y⦄, Bare G x y → Bare H x y
  safe : ∀ S, Safe H S → Safe G S
  k4 : K4Free H
  cap : Cap H
  marked_eq : marked H = marked G
  high_eq : high H = high G
  highCount_eq : highCount H = highCount G
  closed : HighClosed H

theorem completeHigh (G : Host) (k : K4Free G) (c : Cap G) :
    ∃ H : Host, Extension G H := by
  obtain ⟨H, r, least⟩ := minimise missingPairs (Reach G) G .start
  have f := r.fills
  refine ⟨H, r, f.sub, fun _ _ b => f.bare b, fun _ => f.safe, r.k4free k,
    safe_cap_transfer c (fun _ => f.safe), f.marked_eq, r.high_eq, congrArg count r.high_eq, ?_⟩
  intro i j hi hj p
  rw [r.high_eq] at hi hj
  exact least _ (r.step hi hj p) (step_strict p).2.2

namespace Extension

theorem low_adj (s : Extension G H) (lo : ¬ high G v) : H.adj v = G.adj v :=
  s.path.low_adj lo

theorem low_bare (s : Extension G H) (lo : ¬ high G v) : Bare H v = Bare G v :=
  s.path.low_bare lo

theorem low_degree (s : Extension G H) (lo : ¬ high G v) : degree H v = degree G v :=
  congrArg count (s.low_adj lo)

theorem low_bareDegree (s : Extension G H) (lo : ¬ high G v) :
    bareDegree H v = bareDegree G v :=
  congrArg count (s.low_bare lo)

theorem noncolourable (s : Extension G H) (bad : ¬ Colourable (marked G)) :
    ¬ Colourable (marked H) := by
  rw [s.marked_eq]
  exact bad

end Extension
end Erdos151.Order67.HighCompletion
