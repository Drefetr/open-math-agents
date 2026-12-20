import order67_lean.master.Fuel
import order67_lean.lowerprices.Application

/-! If all incoming units are spent at a root, every possible unit
must pay for a nonisolated common neighbour. Two adjacent outsiders
cannot both leave an unpaid marked incidence at the same anchor. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices LowerPrices.Pay
open scoped Classical
variable {G : Host} {r : V → Nat} {v a x : V}

def unitSlot (L : Links G r) (v a x : V) : Prop :=
  (marked G).adj a v ∧ (marked G).adj a x ∧ x ≠ v ∧ ¬ (L.F a).adj v x

theorem central_slot (L : Links G r) (out : outsider G v x) (h : central G v x a) :
    unitSlot L v a x := by
  obtain ⟨va,xa,z,vz,xz,az⟩ := h
  exact ⟨⟨G.symm va,z,G.symm az,G.symm vz⟩,⟨G.symm xa,z,G.symm az,G.symm xz⟩,
    out.1,fun e => L.free a v x z ⟨e,L.extendsLink a x z (G.symm xa) az xz,
      (L.F a).symm (L.extendsLink a v z (G.symm va) az vz)⟩⟩

theorem slot_bound (L : Links G r) (v a : V) : (count (unitSlot L v a) : Int) ≤ L.u v a := by
  by_cases m : (marked G).adj a v
  · let rest := fun z => (marked G).adj a z ∧ z ≠ v
    have lt : count rest < degree (marked G) a :=
      count_lt (fun _ t => t.1) m (fun t => t.2 rfl)
    have dis : count (unitSlot L v a) + degree (L.F a) v ≤ count rest :=
      count_disjoint_le (fun _ h => ⟨h.2.1,h.2.2.1⟩)
        (fun z e => ⟨L.onLink a z v ((L.F a).symm e),fun eq => (L.F a).loopless v (eq ▸ e)⟩)
        (fun _ h => h.2.2.2)
    simp only [Links.u,Links.units,m,if_true]
    omega
  rw [count_empty (fun _ h => m h.1)]
  exact L.nonneg v a

theorem tight_slot (L : Links G r)
    (eq : Exterior41.total (fun z => keep (outsider G v z) (U G v z : Int)) = income L v)
    (slot : unitSlot L v a x) : central G v x a := by
  apply Classical.byContradiction
  intro no
  let T := fun i z => outsider G v z ∧ central G v z i
  have sub (i z : V) (t : T i z) : unitSlot L v i z := central_slot L t.1 t.2
  have le : Exterior41.total (fun i => (count (T i) : Int) + keep (i = a) 1) ≤ income L v := by
    apply Exterior41.total_le
    intro i
    apply Int.le_trans _ (slot_bound L v i)
    by_cases e : i = a
    · subst i
      have strict : count (T a) < count (unitSlot L v a) :=
        count_lt (sub a) slot (fun h => no h.2)
      simp only [keep,if_true]
      omega
    have := count_mono (sub i)
    simp [keep,e]
    omega
  rw [total_add,indicator,count_singleton] at le
  have same : Exterior41.total (fun i => (count (T i) : Int)) =
      Exterior41.total (fun z => keep (outsider G v z) (U G v z : Int)) := by
    unfold U
    simp only [← indicator,take_out]
    rw [transpose]
    apply total_congr
    intro z
    apply total_congr
    intro i
    by_cases out : outsider G v z <;> simp [T,central,keep,out]
  rw [same,eq] at le
  omega

theorem clean_supports (L : Links G r)
    (eq : Exterior41.total (fun x => keep (outsider G v x) (U G v x : Int)) = income L v) :
    CleanSupports G v := by
  intro a x y va ox oy xa ya xy nx ny
  refine ⟨va,?_⟩
  rintro ⟨z,zv,za⟩
  have m : (marked G).adj a v := ⟨G.symm va,z,za,zv⟩
  have vx : (L.F a).adj v x := Classical.byContradiction fun off =>
    nx (tight_slot L eq ⟨m,⟨G.symm xa,y,ya,G.symm xy⟩,ox.1,off⟩)
  have vy : (L.F a).adj v y := Classical.byContradiction fun off =>
    ny (tight_slot L eq ⟨m,⟨G.symm ya,x,xa,xy⟩,oy.1,off⟩)
  exact L.free a v x y ⟨vx,L.extendsLink a x y (G.symm xa) (G.symm ya) xy,(L.F a).symm vy⟩

end Erdos151.Order67.Master
