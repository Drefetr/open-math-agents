import LayerPrices
import StageProfiles

/-! Weighted assignments for exact pairs of counts. The finite test
    uses the strongest target on each interval, including the decreasing
    combined target at thresholds above five. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers

def layerOver (t : Test) (L : Profile) :=
  ws L fun y => if y.gone then overflow t y.e else 0

def layerBase (wide : Bool) (t : Test) (L : Profile) (U : Entries) :=
  tally L U (gain wide t) + (share t:ℤ)*(jointSeven L (tags U)).slack2

def layerBalance (b : Branch) (wide : Bool) (t : Test) (D : ℤ) (L : Profile) (U : Entries) :=
  layerBase wide t L U + layerOver t L - D*target b wide t

def jointLayers (b : Branch) (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) : Prop :=
  jointStage n D L U sharp ∧ ∀ wide t, 0 ≤ layerBalance b wide t D L U

def extreme (lo hi : ℕ) (t : Test) : ℤ :=
  if 0 ≤ coeff t then coeff t * (hi:ℤ) else coeff t * (lo:ℤ)

def passLayer (lo hi : ℕ) (D : ℤ) (L : Profile) (U : Entries) (wide : Bool) (t : Test) :=
  D*extreme lo hi t ≤ layerBase wide t L U + layerOver t L

instance (lo hi : ℕ) (D : ℤ) (L : Profile) (U : Entries) (wide : Bool) (t : Test) :
    Decidable (passLayer lo hi D L U wide t) := by unfold passLayer; infer_instance

/-- From threshold 22 on we can drop the overflow and penalty in the
    two contact tests on these certificates. -/
def layerChecks (lo hi : ℕ) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  0 < D ∧ ∀ wide,
    passLayer lo hi D L U wide .crossing ∧
    (∀ i : Fin 22, passLayer lo hi D L U wide (.contacts i.val) ∧
      passLayer lo hi D L U wide (.combined i.val)) ∧
    D*extreme lo hi (.contacts 22) ≤ layerBase wide (.contacts 22) L U ∧
    D*extreme lo hi (.combined 22) ≤ layerBase wide (.combined 22) L U

instance (lo hi : ℕ) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (layerChecks lo hi D L U) := by unfold layerChecks; infer_instance

variable {lo hi : ℕ} {D : ℤ} {L : Profile} {U : Entries} {b : Branch}

private theorem over_nn (t : Test) (L : Profile) : 0 ≤ layerOver t L := by
  unfold layerOver ws
  apply List.sum_nonneg
  intro i hi
  obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
  apply mul_nonneg (Int.natCast_nonneg _)
  dsimp only
  split
  · cases t <;> simp only [overflow] <;> positivity
  · exact le_rfl

theorem layerChecks.all (h : layerChecks lo hi D L U) (wide : Bool) (t : Test) :
    passLayer lo hi D L U wide t := by
  obtain ⟨pos,a⟩ := h
  obtain ⟨cross,small,low,joint⟩ := a wide
  cases t with
  | crossing => exact cross
  | contacts m =>
    by_cases lt : m < 22
    · exact (small ⟨m,lt⟩).1
    have le : extreme lo hi (.contacts m) ≤ extreme lo hi (.contacts 22) := by
      unfold extreme
      split_ifs <;> simp only [coeff] at * <;> first | omega | (apply mul_le_mul_of_nonneg_right <;> omega)
    exact (mul_le_mul_of_nonneg_left le pos.le).trans
      (low.trans (le_add_of_nonneg_right (over_nn _ _)))
  | combined m =>
    by_cases lt : m < 22
    · exact (small ⟨m,lt⟩).2
    have le : extreme lo hi (.combined m) ≤ extreme lo hi (.combined 22) := by
      unfold extreme
      split_ifs <;> simp only [coeff] at * <;> first | omega | (apply mul_le_mul_of_nonneg_right <;> omega)
    exact (mul_le_mul_of_nonneg_left le pos.le).trans
      (joint.trans (le_add_of_nonneg_right (over_nn _ _)))

theorem layerChecks.balance (h : layerChecks lo hi D L U)
    (a : lo ≤ b.light) (v : b.light ≤ b.broad) (c : b.broad ≤ hi)
    (wide : Bool) (t : Test) : 0 ≤ layerBalance b wide t D L U := by
  have left : lo ≤ b.count wide := by cases wide <;> simp [Branch.count] <;> omega
  have right : b.count wide ≤ hi := by cases wide <;> simp [Branch.count] <;> omega
  have le : target b wide t ≤ extreme lo hi t := by
    unfold target extreme
    split
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast right) (by assumption)
    · exact mul_le_mul_of_nonpos_left (by exact_mod_cast left) (by omega)
  exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left le h.1.le).trans (h.all wide t))

#print axioms layerChecks.all
#print axioms layerChecks.balance
end Erdos151.Cap21.Limit.LiveCell
