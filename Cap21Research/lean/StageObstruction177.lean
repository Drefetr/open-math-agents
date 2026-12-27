import NineObstruction177
import Stage177
import StageDual

/-! A single assignment pays all funded combinations at the pinned cell.
    The generator also includes the old directions at zero new rates. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live (HostPriced)
open Erdos151.PriceCheck.Paired.Live.Stage

/-- Either incidence target is covered by the same profile. -/
theorem stageBoth177 {D : ℤ} {L : Limit.Profile} {U : Entries} (pos : 0 ≤ D)
    (h : jointStage 177 D L U true) (sharp : Bool) : jointStage 177 D L U sharp := by
  have a := h.1.1.1.1.1
  refine ⟨⟨⟨⟨⟨⟨⟨a.1.1, ?_⟩, a.2⟩, h.1.1.1.1.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  have le : 386*D ≤ incidenceScore L U := a.1.2
  exact le_trans (mul_le_mul_of_nonneg_right (by cases sharp <;> decide) pos) le

theorem stageObstruction177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Stage.Fits (problem 177) a w 94 35 (-20) l :=
  stageObstruction a w (L:=Stage177Hosts) (U:=Stage177Entries) (D:=12)
    (stageBoth177 (D:=12) (by decide) stageWitness177 w.base.base.base.base.base.base.sharp) l

theorem stageRejects177 (d : PriceCheck.Paired.Live.Stage.Direction) :
    PriceCheck.Paired.Live.Stage.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => stageObstruction177 _ _ _ (PriceCheck.Paired.Live.Stage.sound ok)

theorem stageNotCovered177 : ¬ PriceCheck.Paired.Live.Stage.Covered (problem 177) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact stageObstruction177 a w l fit

theorem stageCovered178 : PriceCheck.Paired.Live.Stage.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,r,l,fit⟩ := nineCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.Stage.lift fit⟩

#print axioms stageBoth177
#print axioms stageObstruction177
#print axioms stageRejects177
#print axioms stageNotCovered177
#print axioms stageCovered178
end Erdos151.Cap21.Paired
