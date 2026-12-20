import order67_lean.master.LightEleven

/-! Counting ordered incidences between classes in a critical graph. -/
namespace Erdos151.Order67.Master.ElevenLP
open Reduction Exterior41
open scoped Classical

noncomputable def atN (Q : Host) (C : Set67) (x : V) : Set67 := fun y => Q.adj x y ∧ C y
noncomputable def tr (Q : Host) (Y C : Set67) (x : V) : Int := mass Q (atN Q Y x) (atN Q C x)
noncomputable def degC (Q : Host) (C : Set67) (x : V) : Int := count (atN Q C x)
noncomputable def subtotal (C : Set67) (f : V → Int) : Int :=
  Exterior41.total (fun x => keep (C x) (f x))

theorem sides (Q : Host) (X Y : Set67) : subtotal X (degC Q Y) = mass Q X Y := by
  refine total_congr fun x => congrArg (keep (X x)) (congrArg (fun S => (count S : Int)) ?_)
  exact funext fun y => propext and_comm

private theorem exchange (Q : Host) (X Y : Set67) (f : V → V → Int) :
    subtotal X (fun x => subtotal (atN Q Y x) (f x)) =
    subtotal Y (fun y => subtotal (atN Q X y) (fun x => f x y)) := by
  simp only [subtotal,take_out]
  rw [transpose]
  refine total_congr fun y => total_congr fun x => ?_
  have eq := propext (show Q.adj x y ↔ Q.adj y x from ⟨fun e => Q.symm e,fun e => Q.symm e⟩)
  by_cases a : X x <;> by_cases b : Y y <;> simp [keep,a,b,atN,eq]

theorem cyclic (Q : Host) (X Y C : Set67) : subtotal X (tr Q Y C) = subtotal Y (tr Q X C) := by
  unfold tr mass
  rw [show (fun x => total (fun v => keep (atN Q Y x v) (into Q (atN Q C x) v))) =
    (fun x => subtotal (atN Q Y x) (fun y => (into Q (atN Q C x) y : Int))) from rfl]
  rw [exchange]
  refine total_congr fun y => congrArg (keep (Y y)) (total_congr fun x => ?_)
  simp only [into,atN,and_assoc,and_left_comm,and_comm]

private theorem joint (Q : Host) (C : Set67) (x y : V) :
    degC Q C x + degC Q C y ≤ (count C : Int) + into Q (atN Q C x) y := by
  unfold degC into
  rw [← indicator,← indicator,← indicator,← indicator,← total_add,← total_add]
  apply total_le
  intro z
  by_cases c : C z <;> by_cases e : Q.adj x z <;> by_cases g : Q.adj y z <;>
    simp [keep,c,e,g,atN]

theorem overlap (Q : Host) (X Y C : Set67) :
    subtotal X (fun x => (degC Q C x - (count C : Int)) * degC Q Y x - tr Q Y C x) +
    subtotal Y (fun y => degC Q X y * degC Q C y) ≤ 0 := by
  have eq : subtotal Y (fun y => degC Q X y * degC Q C y) =
      subtotal X (fun x => subtotal (atN Q Y x) (degC Q C)) := by
    rw [exchange Q X Y (fun _ => degC Q C)]
    exact total_congr fun y => congrArg (keep (Y y)) (total_keep _ _).symm
  rw [eq]
  unfold subtotal
  rw [← total_add,← total_zero]
  apply total_le
  intro x
  by_cases hx : X x
  · simp only [keep,hx,if_true]
    have bound :
        subtotal (atN Q Y x) (degC Q C) ≤
          tr Q Y C x + degC Q Y x * ((count C : Int) - degC Q C x) := by
      unfold subtotal tr mass
      change _ ≤ _ + (count (atN Q Y x) : Int) * _
      rw [← total_keep,← total_add]
      apply total_le
      intro y
      have := joint Q C x y
      by_cases a : atN Q Y x y <;> simp [keep,a]
      omega
    unfold subtotal keep at bound
    rw [Int.mul_comm (degC Q Y x),Int.sub_mul] at bound
    rw [Int.sub_mul]
    omega
  simp [keep,hx]

#print axioms overlap
#print axioms cyclic
#print axioms sides

end Erdos151.Order67.Master.ElevenLP
