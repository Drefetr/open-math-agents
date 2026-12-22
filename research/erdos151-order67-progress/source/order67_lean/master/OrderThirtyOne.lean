import order67_lean.master.End22
import order67_lean.master.NineBound22
import order67_lean.master.Range36
import order67_lean.master.SevenSparse36

/-! The common-remainder obstruction supplies the last constraint of the
excess-22 price. Equality in the resulting bound at 36 highs forces a
degree-twelve root with seven double groups and a sparse uncovered vertex. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Spend36
open Spend36.Sloped
variable {G Q : Host}

theorem order31_floor (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 31) : 24 ≤ exc Q := by
  have lo := order30_floor a f w (by omega) (by omega)
  have even := LowerDensity.even_exc Q
  by_cases e : exc Q = 22
  · exact (exclude22at31 a f w n e (NineStart.nine_bound a f w n e)).elim
  omega

theorem order31_edges136 (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 31) : 136 ≤ edges Q := by
  have h := order31_floor a f w n
  rw [exc,twice_edges,n] at h
  omega

theorem support31_floor (a : Local) (f : Facts G) (n : supportSize G = 31) :
    24 ≤ exc (J G) := by
  apply Int.le_of_not_gt
  intro small
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have nq := (f.span (by omega) Q w).trans n
  exact Int.not_lt_of_ge (Int.le_trans (order31_floor a f w nq) (exc_le f.free w)) small

theorem last36 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (fl : WitnessCore.OrderFloor G 28) (h : Reduction.highCount G = 36) :
    Exterior G ∧ supportSize G = 31 ∧ exc (J G) = 24 ∧ debt G = 24 ∧
    shortfall G (active G) = 0 ∧
    (Selection.width G = 1372 ∨ Selection.width G = 1376 ∨ Selection.width G = 1380) ∧
    Busy.CapDoubles G 7 ∧ ∃ x v, Reduction.bareDegree G x = 12 ∧ noContact G x = 3 ∧
    count (double35 G x) = 7 ∧ Pure.zeros G x v ∧ highBare G v ≤ 1 := by
  obtain ⟨c,sz,_,cases⟩ := range36 a l f stop done fl h
  have lo := support31_floor a f sz
  rcases cases with small|⟨e,_⟩|⟨e,d,width,cap,x,hx,hz,hk⟩
  · omega
  · omega
  have p := exterior_of_zero f stop done h c
  obtain ⟨v,z,t⟩ := sevenSparse f stop done p hx hz hk
  have bal := debt_identity G
  rw [crossing_identity f.free] at bal
  exact ⟨p,sz,e,d,by omega,width,cap,x,v,hx,hz,hk,z,t⟩

end Erdos151.Order67.Master
