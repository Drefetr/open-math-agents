import order67_lean.master.ConflictPoint37
import order67_lean.master.BusyPoint38
import order67_lean.master.Diameter38

/-! Geometry of each option accepted by the finite price table. -/
namespace Erdos151.Order67.Master.Spend38
open Reduction Exterior41 LowerPrices Conflict37
open private point from order67_lean.master.Pin37
open private low_port from order67_lean.master.ConflictPoint37
open scoped Classical
open private Pure.bare_rev Pure.anchor Pure.marked_zero from order67_lean.lowerprices.Pure
variable {G : Host} {x : V}

def Units (n b t z i j : Nat) : Prop :=
  z ≤ (if b = 11 then 8 else 3) ∧
  i ≤ (14-b)*t ∧ j ≤ (14-b)*(b-t) ∧
  z+i+j ≤ n-(b-t) ∧
  2*(z+j) ≤ (b-t)*(27-2*b+(b-t)) ∧
  (b = 12 → z = 3 → 3 ≤ b-t)

instance (n b t z i j : Nat) : Decidable (Units n b t z i j) := by unfold Units; infer_instance

theorem pin (p : Exterior G) (pure : degree G x = Reduction.bareDegree G x)
    (hi : high G x) :
    2 * ((supportSize G:Int) - ((Reduction.bareDegree G x:Int)-highBare G x)) ≤
      2*(noContact G x:Int) + count (singles G x) +
      neighbours (Selection.bareNet G)
        (fun y => (Reduction.bareDegree G y:Int)-highBare G y) x := by
  have := p.size
  have bound := Exterior41.total_le (point G x)
  rw [total_mul,total_add,total_add,total_mul,indicator,indicator,indicator,
    ← Pay.clipBare_eq] at bound
  rw [Pay.lowOut_eq,pure,Pure.marked_zero pure,keep,if_neg (not_not.mpr hi),
    show Pay.highBare G x = highBare G x from rfl] at bound
  have clip : Pay.clipBare G x = neighbours (Selection.bareNet G)
      (fun y => (Reduction.bareDegree G y:Int)-highBare G y) x := by
    rw [pure_neighbours pure]
    apply Exterior41.total_congr
    intro y
    simp [keep,hi,show Pay.highBare G y = highBare G y from rfl]
  rw [clip] at bound
  change _ ≤ 2 * (count (Pure.zeros G x) : Int) + _ + _
  omega

theorem high_pure (p : Spend38.Exterior G) (a : Initial34.Partition G) (x : V) (h : high G x) :
    degree G x = Reduction.bareDegree G x := p.pure x ((a x).mpr h)

private theorem cover (p : Spend38.Exterior G)
    (a : Initial34.Partition G) (done : Complete G) (hx : high G x) :
    (noContact G x : Int) + count (singles G x) ≤
      (supportSize G:Int) - ((Reduction.bareDegree G x:Int) - highBare G x) := by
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
  have := p.size
  have eq := Pay.lowOut_eq G x
  rw [pure,Pure.marked_zero pure,keep,if_neg (not_not.mpr hx),
    show Pay.highBare G x = highBare G x from rfl] at eq
  omega

theorem partition_units (f : Facts G) (p : Spend38.Exterior G)
    (a : Initial34.Partition G) (done : Complete G) (pr : PureRows G)
    (d : Reduction.bareDegree G x = 11 ∨ Reduction.bareDegree G x = 12) :
    j G x ≤ count (singles G x) ∧
    Units (supportSize G) (Reduction.bareDegree G x) (highBare G x) (noContact G x)
      (count (singles G x) - j G x) (j G x) := by
  have sub : j G x ≤ count (singles G x) := count_mono fun _ e => e.1
  have hi : high G x := by unfold high; omega
  have pure := high_pure p a x hi
  have priv := pr x pure (by omega)
  have i := (port f.cap pure).2
  have j := low_port f.cap a pure
  have miss := miss f p done x hi
  have top := cover p a done hi
  rw [pure,r_eq a x] at miss
  rw [r_eq a x] at j
  have three := anchorThree f p x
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

end Erdos151.Order67.Master.Spend38
