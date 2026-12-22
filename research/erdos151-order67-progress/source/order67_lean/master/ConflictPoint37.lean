import order67_lean.master.Pin37
import order67_lean.master.H37Anchors
import order67_lean.master.H37Miss
import order67_lean.master.LinkUpper

/-! Geometry of each option accepted by the finite price table. -/
namespace Erdos151.Order67.Master.Conflict37
open Reduction Exterior41 LowerPrices
open scoped Classical
open private Pure.bare_rev Pure.anchor Pure.marked_zero from order67_lean.lowerprices.Pure
variable {G : Host} {x : V}

def Units (b t z i j : Nat) : Prop :=
  z ≤ (if b = 11 then 8 else 3) ∧
  i ≤ (14-b)*t ∧ j ≤ (14-b)*(b-t) ∧
  z+i+j ≤ 30-(b-t) ∧
  2*(z+j) ≤ (b-t)*(27-2*b+(b-t)) ∧
  (b = 12 → z = 3 → 3 ≤ b-t)

instance (b t z i j : Nat) : Decidable (Units b t z i j) := by unfold Units; infer_instance

theorem r_eq (a : Initial34.Partition G) (x : V) :
    Selection.r G x = Reduction.bareDegree G x - highBare G x := by
  have := Initial34.br a x
  rw [Initial34.ht]
  omega

theorem high_pure (p : Spend37.Exterior G) (a : Initial34.Partition G) (x : V) (h : high G x) :
    degree G x = Reduction.bareDegree G x := p.pure x ((a x).mpr h)

private theorem cover (p : Spend37.Exterior G) (h : Reduction.highCount G = 37)
    (a : Initial34.Partition G) (done : Complete G) (hx : high G x) :
    (noContact G x : Int) + count (singles G x) ≤
      30 - ((Reduction.bareDegree G x:Int) - highBare G x) := by
  have pure := high_pure p a x hx
  have inc (u) (hu : Pure.zeros G x u) : Pay.lowOut G x u := by
    refine ⟨⟨hu.1,hu.2.1⟩,?_⟩
    intro hi
    obtain ⟨y,xy,uy⟩ := done x u hu.1.symm hu.2.1
    exact hu.2.2 ⟨y,Pure.anchor pure (G.symm xy),Pure.bare_rev
      (Pure.anchor (high_pure p a u hi) (G.symm uy))⟩
  have top : noContact G x + count (singles G x) ≤ count (Pay.lowOut G x) := by
    apply count_disjoint_le inc (fun _ e => e.1)
    intro u hu e
    have none : Pay.B G x u = 0 := count_empty fun y t =>
      hu.2.2 ⟨y,Pure.anchor pure t.1,Pure.bare_rev t.2⟩
    have := e.2
    omega
  have eq := Pay.lowOut_eq G x
  rw [h,pure,Pure.marked_zero pure,keep,if_neg (not_not.mpr hx),
    show Pay.highBare G x = highBare G x from rfl] at eq
  omega

private theorem low_port (cap : Cap G) (a : Initial34.Partition G)
    (pure : degree G x = Reduction.bareDegree G x) :
    (j G x:Int) ≤ (14-(Reduction.bareDegree G x:Int))*Selection.r G x := by
  apply Int.le_trans (port cap pure).1
  rw [Int.mul_comm]
  change _ ≤ (count (fun u => active G u ∧ Reduction.Bare G x u):Int) * _
  rw [← total_keep]
  apply Exterior41.total_le
  intro y
  change keep (Reduction.Bare G x y) _ ≤ _
  have c : ¬ high G y ↔ active G y := by rw [← a y,not_not]
  by_cases t : Reduction.Bare G x y <;> by_cases r : active G y <;>
    simp [keep,c,t,r]

def kc (b t i j : Nat) : Nat := (i-t)+(j-(b-t))

def mc (b t i j : Nat) : Nat := (i-2*t)+(j-2*(b-t))

def demand (b t z i j : Nat) : Nat :=
  let k := kc b t i j
  if b = 11 then (z-3)*k + mc b t i j*((k+1)/2-1) + z*(z-1)/2 - (z*z)/3
  else (z+k)*(z+k-1)/2

theorem partition_units (f : Facts G) (p : Spend37.Exterior G) (h : Reduction.highCount G = 37)
    (a : Initial34.Partition G) (done : Complete G) (pr : PureRows G)
    (d : Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12) :
    j G x ≤ count (singles G x) ∧
    Units (Reduction.bareDegree G x) (highBare G x) (noContact G x)
      (count (singles G x) - j G x) (j G x) := by
  have sub : j G x ≤ count (singles G x) := count_mono fun _ e => e.1
  have hi : high G x := by unfold high; omega
  have pure := high_pure p a x hi
  have priv := pr x pure (by omega)
  have i := (port f.cap pure).2
  have j := low_port f.cap a pure
  have miss := H37.miss f p done x hi
  have top := cover p h a done hi
  rw [pure,r_eq a x] at miss
  rw [r_eq a x] at j
  have three := H37.anchorThree f p x
  rw [r_eq a x] at three
  have lim := highBare_le G x
  refine ⟨sub,?_,?_,?_,?_,?_,?_⟩
  · rcases d with t|t
    · simpa [t] using priv.zero11 t
    simpa [t] using priv.zero12 t
  · rcases d with t|t <;> rw [t] at i ⊢ <;> omega
  · rcases d with t|t <;> rw [t] at j ⊢ <;> omega
  · omega
  · apply Int.ofNat_le.mp
    simp only [Int.natCast_mul,Int.natCast_add]
    have : ((27-2*Reduction.bareDegree G x:Nat):Int) = 27-2*(Reduction.bareDegree G x:Int) := by omega
    rw [this]
    exact miss
  exact three

end Erdos151.Order67.Master.Conflict37
