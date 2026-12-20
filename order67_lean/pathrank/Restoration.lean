import order67_lean.pathrank.Core
import order67_lean.failure65.Pair
import order67_lean.failure65.Endpoint
import order67_lean.failure65.Two

/-! Conversion to the full critical prescription of Lean 13. This is
valid even though the original minimisation fixes both path edges. -/
namespace Erdos151.Order67.PathRank
open Reduction Exterior41

variable {Q H : Host} {v x y z : V}

theorem PathCore.critical (p : PathCore Q H v x y z) (k : K4Free Q) :
    Failure.Critical H (pathSet x y z) := by
  have spoke : ∀ i, pathSet x y z i → Q.adj v i := by
    rintro i (rfl|rfl|rfl)
    · exact p.path.vx
    · exact p.path.vy
    · exact p.path.vz
  refine ⟨k.mono p.subQ,p.good,fun i j l a b c t =>
    k v i j l (spoke i a) (spoke j b) (spoke l c) (t.mono p.subQ),p.fails,?_⟩
  intro R s proper
  by_cases both : R.adj x y ∧ R.adj y z
  · exact p.restore R s proper both.1 both.2
  have lone : ∃ c, Good R c ∧ (R.adj x y → c x y = true) ∧ (R.adj y z → c y z = true) := by
    by_cases a : R.adj x y
    · obtain ⟨c,hc,t⟩ := normalise (p.good.mono s) x y
      exact ⟨c,hc,fun _ => t,fun e => (both ⟨a,e⟩).elim⟩
    obtain ⟨c,hc,t⟩ := normalise (p.good.mono s) y z
    exact ⟨c,hc,fun e => (a e).elim,fun _ => t⟩
  obtain ⟨c,hc,a,b⟩ := lone
  refine ⟨c,hc,?_⟩
  rintro i j (rfl|rfl|rfl) (rfl|rfl|rfl) e
  · exact (R.loopless _ e).elim
  · exact a e
  · exact (p.xz (s e)).elim
  · exact (hc.1 ..).trans (a (R.symm e))
  · exact (R.loopless _ e).elim
  · exact b e
  · exact (p.xz (s (R.symm e))).elim
  · exact (hc.1 ..).trans (b (R.symm e))
  · exact (R.loopless _ e).elim

theorem PathCore.pair_survive (p : PathCore Q H v x y z) (k : K4Free Q)
    {w : V} (hw : Failure.free H (pathSet x y z) w) (L : List (V × V))
    (ok : ∀ t ∈ L, Failure.FreePair H (pathSet x y z) w t.1 t.2) :
    ∃ c, R13.Sieve.run H w L c :=
  (p.critical k).pair_survive hw L ok

#print axioms PathCore.critical
#print axioms PathCore.pair_survive

end Erdos151.Order67.PathRank
