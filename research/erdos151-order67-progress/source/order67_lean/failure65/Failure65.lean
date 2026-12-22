import order67_lean.failure65.Cert
import order67_lean.failure65.Sound
import order67_lean.failure65.Orient
import order67_lean.failure65.Ten

/-! The only two outstanding hypotheses are orientation coverage on
eleven positions and local star coverage. Both are explicit parameters. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

variable {G K Q : Host} {X : Set67}

/-- All masks in every listed graph have been tested by the kernel.
Here the two coverage results are applied to exactly the same graph. -/
theorem eleven (heads : HeadCensus) (stars : StarCoverage)
    (m : Small K X) (s : Closed K X) (n : count (free K X) = 11) : False := by
  have no : ¬ HasHeads K (free K X) := fun a => m.bad (blue_of_heads m.four m.triangle a)
  obtain ⟨c,mem,real⟩ := heads K _ m.four n no
  exact check_sound stars m s n real (List.all_eq_true.mp verified c mem)

theorem prescription (positions : PositionCensus) (stars : StarCoverage)
    (four : K4Free K) (ok : Colourable K) (tf : NoTriangle K X)
    (size : count X ≤ 9) (bad : ¬ Blue K X) : 130 ≤ twice K := by
  rw [twice_edges]
  apply Classical.byContradiction
  intro small
  obtain ⟨J,Y,_,m,stop⟩ := reduce_fixed four ok tf bad size (by omega)
  have heads := orientation_sound positions
  by_cases few : count (free J Y) ≤ 10
  · exact m.bad (ten_extension heads m.four m.triangle m.few m.size few)
  have s := stop.resolve_left few
  have := m.toCritical.eleven_bound s m.few
  exact eleven heads stars m s (by omega)

/-- The witness, its order, and its caps play no role in the local theorem. -/
theorem generic (positions : PositionCensus) (stars : StarCoverage) (Q : Host) :
    Failure65 Q :=
  fun _ _ _ four ok tf size bad => prescription positions stars four ok tf size bad

/-- The second field of Exterior41.Inputs. -/
theorem failure (positions : PositionCensus) (stars : StarCoverage) (G : Host) :
    ∀ Q, Witness G Q → order Q ≤ 26 → AllCaps Q → Failure65 Q :=
  fun Q _ _ _ => generic positions stars Q

/-- An explicit upper edge budget avoids any order restriction. It applies
also to a 27-vertex witness when its own edge count is at most 123. -/
theorem allowance (floor : Failure65 Q) (mx : edges Q ≤ 123)
    (sub : Sub K Q) (four : K4Free K) (ok : Colourable K)
    (tf : NoTriangle K X) (size : count X ≤ 9) (bad : ¬ Blue K X) :
    edges Q - edges K ≤ 58 := by
  have h := floor K X sub four ok tf size bad
  rw [twice_edges] at h
  omega

theorem starts (positions : PositionCensus) (stars : StarCoverage)
    (four : K4Free G) (w : Witness G Q) (small : order Q ≤ 26)
    (caps : AllCaps Q) : Starts Q :=
  loss_budget (four.mono (w.1.trans (marked_sub G))) w.2 caps small
    (failure positions stars G Q w small caps)

/-- Only the numerical bound on M needs N ≤ 26. All restrictions retain
their original labels and inherit colourability from Q minus v. -/
theorem delete58 (positions : PositionCensus) (stars : StarCoverage)
    (four : K4Free G) (w : Witness G Q) (small : order Q ≤ 26)
    (caps : AllCaps Q) {x v : V} (e : Q.adj x v) {S : Set67}
    (sub : ∀ y, prescribed Q x v y → S y) (out : ¬ S v)
    (bad : ¬ Blue (cut Q S) (prescribed Q x v)) :
    edges Q - edges (cut Q S) ≤ 58 := by
  have h := (starts positions stars four w small caps x v e).2.2.2 S sub out bad
  rw [twice_edges,twice_edges] at h
  omega

end Erdos151.Order67.Failure
