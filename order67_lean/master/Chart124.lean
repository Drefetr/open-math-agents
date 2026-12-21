import order67_lean.master.PathTest124
import order67_lean.master.Slim124

/-! The path bounds on an order-28 witness validate the starting
masks and every path test used in the interval certificates. -/
namespace Erdos151.Order67.Master.Price124
open Reduction Exterior41 Lower33 PathRank
variable {G Q : Host} {x : V} {g : Group} {m : Nat}

private theorem bounds (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q ≤ 24) : Short Q ∧ Seven Q := by
  have k := f.free.mono (w.1.trans (marked_sub G))
  have top := twelve28 a f w n (by omega)
  have M : edges Q ≤ 124 := by
    rw [exc,twice_edges] at e
    omega
  exact ⟨fun _ _ _ _ _ p => Path125.short124 a k w.2 n M top p,
    fun _ _ _ _ _ p => Path125.triple_bound a k w.2 n M top p⟩

theorem paths_ok (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q ≤ 24) (c : Chart Q x g m) (fc : Forces c) : good g m = true :=
  paths_initial (f.free.mono (w.1.trans (marked_sub G))) w.2 c fc (bounds a f w n e).1

theorem path_safe (a : Local) (f : Facts G) (w : Witness G Q) (n : order Q = 28)
    (e : exc Q ≤ 24) (c : Chart Q x g m) (fc : Forces c)
    (l u : Vec g) (lo : ∀ i, 8 + l i ≤ degree Q (c.f i)) (hi : ∀ i, degree Q (c.f i) ≤ 8 + u i)
    (ok : badPaths g m l u = true) : False := by
  obtain ⟨short,seven⟩ := bounds a f w n e
  exact path_test (f.free.mono (w.1.trans (marked_sub G))) w.2 c fc short seven l u lo hi ok

end Erdos151.Order67.Master.Price124
