import ForkProfiles

/-! A first deletion uses one full unit of one host type. Repeated
    entries for that same host and deletion state can be added. -/
namespace Erdos151.PriceCheck.Paired.Live.First
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial

def same (x y : CutRow) :=
  x.m = y.m ∧ x.b = y.b ∧ x.a = y.a ∧ x.q = y.q ∧ x.live = y.live

instance (x y : CutRow) : Decidable (same x y) := by unfold same; infer_instance

theorem same_iff {x y : CutRow} : same x y ↔ x = y := by
  cases x
  cases y
  simp [same]

def matchesRow (x y : CutRow) (e B : ℤ) :=
  same x y ∧ e = x.excess ∧ B = x.b

instance (x y : CutRow) (e B : ℤ) : Decidable (matchesRow x y e B) := by
  unfold matchesRow
  infer_instance

def root (f : Fork.Support) : CutRow :=
  if f.high then ⟨21,0,0,21,true⟩ else ⟨18,3,0,18,true⟩

#print axioms same_iff
end Erdos151.PriceCheck.Paired.Live.First

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Adaptive.Trial
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Fork (Support)
open Erdos151.PriceCheck.Paired.Live.First

def firstWeight (x : CutRow) (y : Sample) : ℤ :=
  if y.role = Role.pre ∧ matchesRow x y.x y.e y.B then 1 else 0

def firstMass (L : Profile) (x : CutRow) := ws L (firstWeight x)

def firstUnit (D : ℤ) (L : Profile) (x : CutRow) : Prop :=
  D ≤ firstMass L x ∧
  (L.all fun u => decide (u.2.onSet → initial u.2.x ≤ initial x)) = true

instance (D : ℤ) (L : Profile) (x : CutRow) : Decidable (firstUnit D L x) := by
  unfold firstUnit
  infer_instance

def firstTest (D : ℤ) (L : Profile) : Bool :=
  L.any fun u => decide (u.2.role = Role.pre ∧ firstUnit D L u.2.x)

theorem first_present {D L x} (pos : 0 < D) (unit : firstUnit D L x) :
    ∃ u ∈ L, u.2.role = Role.pre ∧ u.2.x = x ∧ u.2.e = x.excess ∧ u.2.B = x.b := by
  by_contra! h
  have zero : firstMass L x = 0 := by
    apply List.sum_eq_zero
    intro i hi
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hi
    simp only [firstWeight]
    split
    · rename_i test
      exact (h u hu test.1 (same_iff.mp test.2.1).symm test.2.2.1 test.2.2.2).elim
    · exact mul_zero _
  exact (not_lt_of_ge unit.1) (zero.symm ▸ pos)

theorem firstTest_iff {D L} (pos : 0 < D) :
    firstTest D L = true ↔ ∃ x, firstUnit D L x := by
  constructor
  · intro h
    obtain ⟨u,_,ok⟩ := List.any_eq_true.mp h
    exact ⟨u.2.x,(of_decide_eq_true ok).2⟩
  · rintro ⟨x,h⟩
    obtain ⟨u,hu,pre,rfl,_⟩ := first_present pos h
    exact List.any_eq_true.mpr ⟨u,hu,decide_eq_true ⟨pre,h⟩⟩

theorem firstUnit.initialMax {D L x} (h : firstUnit D L x) (pos : 0 < D) : initialMax L := by
  obtain ⟨u,hu,pre,rfl,e,B⟩ := first_present pos h
  exact List.any_eq_true.mpr ⟨u,hu,Bool.and_eq_true_iff.mpr ⟨decide_eq_true ⟨pre,e,B⟩,h.2⟩⟩

def jointFirst (b : Branch) (f : Support) (n : ℕ) (D : ℤ) (L : Profile) (U : Entries)
    (sharp : Bool) : Prop := jointFork b f n D L U sharp ∧ firstTest D L

def firstChecks (b : Branch) (f : Support) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  forkChecks b f D L U ∧ firstUnit D L (root f)

instance (b : Branch) (f : Support) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (firstChecks b f D L U) := by unfold firstChecks; infer_instance

theorem firstChecks.all {b f D L U} (h : firstChecks b f D L U) (sharp : Bool) :
    jointFirst b f 177 D L U sharp :=
  ⟨h.1.all sharp,(firstTest_iff h.1.1.2.1.1).mpr ⟨_,h.2⟩⟩

#print axioms first_present
#print axioms firstTest_iff
#print axioms firstUnit.initialMax
#print axioms firstChecks.all
end Erdos151.Cap21.Limit.LiveCell
