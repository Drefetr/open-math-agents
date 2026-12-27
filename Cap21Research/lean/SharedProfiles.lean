import LayerProfiles
import SharedPrices

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Shared

def sharedOver (t : Test) (L : Profile) :=
  ws L fun y => if y.gone then overflow t y.e else 0

def sharedBase (b : Branch) (t : Test) (L : Profile) (U : Entries) :=
  tally L U (gain b t) + (share t:ℤ)*(jointSeven L (tags U)).slack2

def sharedBalance (b : Branch) (t : Test) (D : ℤ) (L : Profile) (U : Entries) :=
  sharedBase b t L U + sharedOver t L - D*target b t

def jointShared (b : Branch) (n : ℕ) (D : ℤ) (L : Profile) (U : Entries) (sharp : Bool) : Prop :=
  jointLayers b n D L U sharp ∧ ∀ t, 0 ≤ sharedBalance b t D L U

/-- Beyond threshold 21 drop all overflow payments and use monotonicity
    of the target. Both selectors use the same host weights. -/
def sharedChecks (b : Branch) (D : ℤ) (L : Profile) (U : Entries) : Prop :=
  0 < D ∧ 0 ≤ sharedBalance b .crossing D L U ∧ 0 ≤ sharedBalance b .difference D L U ∧
  ∀ wide, 0 ≤ sharedBalance b (.mass wide) D L U ∧ 0 ≤ sharedBalance b (.empty wide) D L U ∧
    (∀ m : Fin 22, 0 ≤ sharedBalance b (.trigger wide m.val) D L U) ∧
    D * target b (.trigger wide 22) ≤ sharedBase b (.trigger wide 22) L U

instance (b : Branch) (D : ℤ) (L : Profile) (U : Entries) :
    Decidable (sharedChecks b D L U) := by unfold sharedChecks; infer_instance

theorem sharedChecks.all {b : Branch} {D : ℤ} {L : Profile} {U : Entries}
    (h : sharedChecks b D L U) (t : Test) : 0 ≤ sharedBalance b t D L U := by
  obtain ⟨pos,cross,diff,wide⟩ := h
  cases t with
  | mass w => exact (wide w).1
  | empty w => exact (wide w).2.1
  | difference => exact diff
  | crossing => exact cross
  | trigger w m =>
    obtain ⟨_,_,small,large⟩ := wide w
    by_cases lt : m < 22
    · exact small ⟨m,lt⟩
    have le : target b (.trigger w m) ≤ target b (.trigger w 22) := by
      simp only [target]
      apply mul_le_mul_of_nonneg_right <;> omega
    have nn : 0 ≤ sharedOver (.trigger w m) L := by
      unfold sharedOver ws
      apply List.sum_nonneg
      intro i hi
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hi
      apply mul_nonneg (Int.natCast_nonneg _)
      dsimp only
      split
      · simp only [overflow]; positivity
      · exact le_rfl
    exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_left le pos.le).trans
      (large.trans (le_add_of_nonneg_right nn)))

#print axioms sharedChecks.all
end Erdos151.Cap21.Limit.LiveCell
