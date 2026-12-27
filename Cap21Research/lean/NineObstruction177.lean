import FiveObstruction177
import Nine177
import NineDual

/-! A single assignment pays all funded combinations at the pinned cell.
    The generator also includes the old directions at zero new rates. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap21.Limit.LiveCell
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck.Paired.Live (HostPriced)
open Erdos151.PriceCheck.Paired.Live.Nine

/-- The same denominator-five profile works for either incidence target. -/
theorem nineBoth177 (sharp : Bool) :
    jointNine 177 5 NineFifths177Hosts NineFifths177Entries sharp := by
  have h := nineFifthsWitness177
  have a := h.1.1.1.1
  refine ⟨⟨⟨⟨⟨⟨a.1.1, ?_⟩, a.2⟩, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  have le : 1930 ≤ incidenceScore NineFifths177Hosts NineFifths177Entries := a.1.2
  exact le_trans (by cases sharp <;> decide) le

theorem nineObstruction177 (a : PriceCheck.Paired.Offer) (w : Prices) (l : Bounds) :
    ¬ PriceCheck.Paired.Live.Nine.Fits (problem 177) a w 94 35 (-20) l :=
  nineObstruction a w (L:=NineFifths177Hosts) (U:=NineFifths177Entries) (D:=5)
    (nineBoth177 w.base.base.base.base.base.sharp) l

theorem nineRejects177 (d : PriceCheck.Paired.Live.Nine.Direction) :
    PriceCheck.Paired.Live.Nine.accepts (problem 177) d 94 35 (-20) = false := by
  apply Bool.eq_false_iff.mpr
  exact fun ok => nineObstruction177 _ _ _ (PriceCheck.Paired.Live.Nine.sound ok)

theorem nineNotCovered177 : ¬ PriceCheck.Paired.Live.Nine.Covered (problem 177) := by
  intro h
  obtain ⟨a,w,l,fit⟩ := h 94 35 (by decide) (by decide) (-20) (by decide) (by decide)
  exact nineObstruction177 a w l fit

theorem nineCovered178 : PriceCheck.Paired.Live.Nine.Covered (problem 178) := by
  intro s k lo hi m bot top
  obtain ⟨a,r,l,fit⟩ := fiveCovered178 s k lo hi m bot top
  exact ⟨a,_,l,PriceCheck.Paired.Live.Nine.lift fit⟩

#print axioms nineBoth177
#print axioms nineObstruction177
#print axioms nineRejects177
#print axioms nineNotCovered177
#print axioms nineCovered178
end Erdos151.Cap21.Paired
