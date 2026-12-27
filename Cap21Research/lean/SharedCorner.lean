import SharedProfiles
import StageObstruction177

/-! At an off-diagonal corner each selector must pass at its own count.
    No rectangular interval of accepted counts is required. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers

def cornerChecks (b : Branch) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  jointStage 177 D L U true ∧ sharedChecks b D L U ∧
  ∀ w, 0 ≤ layerBalance b w .crossing D L U ∧
    (∀ i : Fin 22, 0 ≤ layerBalance b w (.contacts i.val) D L U ∧
      0 ≤ layerBalance b w (.combined i.val) D L U) ∧
    D*target b w (.contacts 22) ≤ layerBase w (.contacts 22) L U ∧
    D*target b w (.combined 22) ≤ layerBase w (.combined 22) L U

instance (b : Branch) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (cornerChecks b D L U) := by unfold cornerChecks; infer_instance

theorem cornerChecks.all {b : Branch} {D : ℤ} {L : Profile} {U : Entries}
    (h : cornerChecks b D L U) (sharp : Bool) : jointShared b 177 D L U sharp := by
  obtain ⟨stage,shared,tests⟩ := h
  refine ⟨⟨Erdos151.Cap21.Paired.stageBoth177 shared.1.le stage sharp,?_⟩,shared.all⟩
  intro w t
  have tail (a c : Test) (le : coeff a ≤ coeff c)
      (same : layerBase w c L U = layerBase w a L U)
      (ok : D*target b w c ≤ layerBase w c L U) : 0 ≤ layerBalance b w a D L U := by
    have nn : 0 ≤ layerOver a L := by
      unfold layerOver ws
      apply List.sum_nonneg
      intro i hi
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hi
      apply mul_nonneg (Int.natCast_nonneg _)
      dsimp only
      split
      · cases a <;> simp only [overflow] <;> positivity
      · exact le_rfl
    have bound : target b w a ≤ target b w c :=
      mul_le_mul_of_nonneg_right le (Int.natCast_nonneg _)
    rw [same] at ok
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left bound shared.1.le).trans
      (ok.trans (le_add_of_nonneg_right nn)))
  obtain ⟨cross,small,contacts,both⟩ := tests w
  cases t with
  | crossing => exact cross
  | contacts m =>
    by_cases lt : m < 22
    · exact (small ⟨m,lt⟩).1
    exact tail _ (.contacts 22) (by simp only [coeff]; omega) rfl contacts
  | combined m =>
    by_cases lt : m < 22
    · exact (small ⟨m,lt⟩).2
    exact tail _ (.combined 22) (by simp only [coeff]; omega) rfl both

#print axioms cornerChecks.all
end Erdos151.Cap21.Limit.LiveCell
