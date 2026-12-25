import GeneralCap14CoreBandGraph
import GeneralCap14Walk

/-!
Terminal lower prices for the maximum-remaining-bare-degree walk.
Five lengths at orders 85 through 89 require only nine terminal orders.
The extra comparison at 89 is for the colourable case.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

open Finset Erdos151.General Erdos151.GeneralContactEstimates
open scoped Classical

/-- Order, slope and intercept are checked against the core cap-13
comparison floors. Each floor counts unordered edges. -/
def edgeLine (m : Nat) : Nat × Int × Int :=
  [(464,11,336), (480,11,349), (497,11,363), (514,10,390), (532,11,392),
   (551,11,408), (570,11,424), (589,12,426), (608,14,414), (890,44,10)][m-80]?.getD (0,0,0)

def edgeTest (m : Nat) : Bool :=
  let (f,a,u) := edgeLine m
  decide (0 < (m : Int)-2*a ∧ ((m : Int)-2*a)*((f : Int)-1) < (m : Int)*u) &&
  (List.range 15).all fun d =>
    decide (a*d + u ≤ (d : Int)*d + CoreBand.core13Floor (m-d-1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem edgeTest_checked :
    (List.range 10).all (fun i => edgeTest (80+i)) = true := by decide +kernel

theorem edgeFloor {n m : Nat} (lo : 80 ≤ m) (hi : m ≤ 89) :
    GeneralAllowance.ComparisonEdgeFloor (N := n) 14 m (edgeLine m).1 := by
  have check := List.all_eq_true.mp edgeTest_checked (m-80) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at check
  unfold edgeTest at check
  obtain ⟨f,a,u,h⟩ : ∃ f a u, edgeLine m = (f,a,u) := ⟨_,_,_,rfl⟩
  rw [h] at check ⊢
  dsimp only at check ⊢
  obtain ⟨arith,lines⟩ := Bool.and_eq_true_iff.mp check
  have arithmetic := of_decide_eq_true arith
  apply comparisonEdgeFloor_supportingLine (slope := a)
    (intercept := u) (b := fun d => CoreBand.core13Floor (m-d-1))
  · intro d _ _
    exact CoreBand.core13Floor_valid _
  · intro d hd _
    exact of_decide_eq_true (List.all_eq_true.mp lines d (List.mem_range.mpr (by omega)))
  · intro e he
    by_contra! bad
    have mul := Int.mul_le_mul_of_nonneg_left
      (show (e : Int) ≤ (f : Int)-1 by omega) (le_of_lt arithmetic.1)
    linarith only [mul,arithmetic.2,he]

variable {n : Nat} {G : SimpleGraph (Fin n)} {P : Finset (Fin n)}

theorem side_cap_of {C : Nat} {D c} (t : Trim G P D c) (b : Bool) (cap : graphCap G C)
    (S : Finset (Fin n)) (inc : S ⊆ P) (ind : (side t b).IsIndepSet S) :
    S.card ≤ C := by
  apply cap_finset cap S
  constructor
  · intro x hx y hy z hz tri
    obtain ⟨xy,xz,yz⟩ := tri
    have no {u v} (hu : u ∈ S) (hv : v ∈ S) (e : D.Adj u v ∧ c u v = b) : False :=
      ind hu hv e.1.ne ⟨Or.inr e, inc hu, inc hv⟩
    exact (t.both x y z (inc hx) (inc hy) (inc hz) xy yz xz.symm b).elim
      (no hx hy) (fun h => h.elim (no hy hz) (no hz hx))
  · intro x hx y hy bareEdge
    exact ind hx hy bareEdge.1.ne ⟨Or.inl bareEdge, inc hx, inc hy⟩

theorem side_cap14 {D c} (t : Trim G P D c) (b : Bool) (cap : graphCap G 14)
    (S : Finset (Fin n)) (inc : S ⊆ P) (ind : (side t b).IsIndepSet S) :
    S.card ≤ 14 :=
  side_cap_of t b cap S inc ind

theorem side_lower (cap : graphCap G 14)
    {m : Nat} (size : P.card = m) (lo : 80 ≤ m) (hi : m ≤ 89)
    {D c} (t : Trim G P D c) (b : Bool) :
    ((edgeLine m).1 : Int) ≤ GeneralAllowance.graphEdgeCount (side t b) := by
  unfold GeneralAllowance.graphEdgeCount
  exact_mod_cast edgeFloor lo hi P _ size (side_triangleFree t b)
    (fun {_ _} e => e.2) (side_cap14 t b cap)

def endpointTest (n k : Nat) : Bool :=
  decide (2184 + 36*((n : Int)-85) ≤
    4*((edgeLine (n-1-k)).1 : Int) + fee k + 20*k)

theorem endpoints_checked :
    ((List.range 5).all fun k => (List.range 5).all fun j =>
      endpointTest (85+j) k) = true := by decide +kernel

/-- Both side comparisons and the payment belong to the very same
walk. The nonnegative crossing credit is discarded only at this step. -/
theorem endpoint_lower (lo : 85 ≤ n) (hi : n ≤ 89) (cap : graphCap G 14)
    {k : Nat} (length : k ≤ 4) {p a : Int} (w : Walk G (k+1) P p a)
    (good : GraphColourable (restrict (markedGraph G) P)) (paid : fee k ≤ p + 2*D14 G) :
    2184 + 36*((n : Int)-85) ≤ graphWidth G + 2*D14 G + 20*k := by
  obtain ⟨c,good⟩ := good
  obtain ⟨size,_,a0,_⟩ := accounting w
  have lower := raw_terminal_width w good
  have edges := side_lower cap (show P.card = n-1-k by omega)
    (by omega) (by omega) (untrimmed good)
  have left := edges false
  have right := edges true
  have row := List.all_eq_true.mp endpoints_checked k (List.mem_range.mpr (by omega))
  have entry := List.all_eq_true.mp row (n-85) (List.mem_range.mpr (by omega))
  rw [Nat.add_sub_of_le lo] at entry
  have bounds := of_decide_eq_true entry
  omega

end Erdos151.GeneralLower.PaidDeletion.DirectBand
