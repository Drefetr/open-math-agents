import order67_lean.failure65.Two
import order67_lean.failure65.Pair
import order67_lean.failure65.Endpoint
import order67_lean.failure65.Stars

/-! Alternate entry for the local census. This obligation contains no
failed prescription, graph size, edge budget or minimality hypothesis. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

open R13.Endpoint

/-- Inputs of the relaxed link calculation. The only vertices whose
link tests matter are the root and the outside light vertices. No
assertion about the degrees of prescribed vertices is used. -/
structure RootTests (K : Host) (X : Set67) (v : V) : Prop where
  four : K4Free K
  root : free K X v
  sees : Sees K X v
  strong : ∀ u, u = v ∨ light K X u → R13.Strong K (K.adj u)
  two : ∀ u w, u = v ∨ light K X u → K.adj u w →
    ∃ a b, a ≠ b ∧ K.adj u a ∧ K.adj w a ∧ K.adj u b ∧ K.adj w b
  upper : ∀ u w, u = v ∨ light K X u → K.adj u w →
    count (fun z => K.adj u z ∧ K.adj w z) + 4 ≤ degree K u
  lightPair : ∀ u w, light K X u → light K X w → K.adj u w →
    count (fun z => K.adj u z ∧ K.adj w z) ≤ 3
  sieve : PairTest K X v
  endpoint : ∀ u, light K X u → K.adj v u →
    ∃ c, Fixed K (pair v u) c ∧
      ∀ a b, Family K (pair v u) c v a → Family K (pair v u) c u b →
        ∀ t : Bool, ∃ i, K.adj v i ∧ K.adj u i ∧ a i = t ∧ b i = t

theorem Critical.rootTests {K : Host} {X : Set67} {v : V}
    (m : Critical K X) (hv : free K X v) (s : Sees K X v) : RootTests K X v := by
  have out (u) (h : u = v ∨ light K X u) : free K X u :=
    h.elim (fun e => e.symm ▸ hv) (fun a => a.1)
  exact ⟨m.four,hv,s,fun u h => ⟨m.eight (out u h),m.strong (out u h)⟩,
    fun u _ h e => m.two (out u h).2 e,fun u _ h e => m.codegree (out u h) e,
    fun _ _ a b e => m.light_codegree a.1 b.1 e a.2 b.2,
    m.pair_test hv,fun _ h e => m.endpoint hv h.1 e⟩

/-- A sufficient, more general alternative to StarCoverage. Only the
root sees a prescribed edge by assumption. No other row is constrained. -/
def RootCoverage : Prop :=
  ∀ (K : Host) (X : Set67) (v : V), RootTests K X v →
    (degree K v = 8 → ∃ r ∈ profiles8, Fits K X v r) ∧
    (degree K v = 9 → ∃ r ∈ profiles9, Fits K X v r)

theorem star_of_roots (localRows : RootCoverage) : StarCoverage :=
  fun K X m closed _ v hv =>
    localRows K X v (m.toCritical.rootTests hv (closed v hv.1 hv.2))

end Erdos151.Order67.Failure
