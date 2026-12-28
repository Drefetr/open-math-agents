import SortedQuotes
import SortedBounds177

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 0
open Maximum
set_option maxRecDepth 131072

def selection (ix : List ℕ) := ix.map fun n => catalog[n]?.getD quote0

theorem selectedValid (all : ∀ r ∈ catalog, r.valid) (ix : List ℕ) :
    ∀ r ∈ selection ix, r.valid := by
  intro r hr
  obtain ⟨n,_,rfl⟩ := List.mem_map.mp hr
  apply all
  cases h : catalog[n]? with
  | none => exact List.mem_cons_self
  | some r => exact List.mem_of_getElem? h

def Rejected (v : Point) := ∃ (rs : List Quote) (ts : List Tree),
  (∀ r ∈ rs, r.valid) ∧ screen rs v ts

theorem blockedSingle {v : Point} {h a X Z : ℕ} {D L U sharp}
    (ok : Rejected v) (hx : v.bound ≤ X) (p : Single v.pair v.flags h a X Z D L U sharp) :
    False := by
  obtain ⟨rs,ts,valid,paid⟩ := ok
  obtain ⟨⟨prior,_⟩,z,v',w,t,r,y,unit,bill⟩ := p
  obtain ⟨i,ht⟩ := toBand unit
  have pos := prior.1.live.1.1.1.2.1.1
  exact screen_sound valid paid hx unit.1.1.1.1.1 prior
    (i:=i) ⟨ht,fun sec small => raised pos unit bill sec (Counts.small ht pos small)⟩

#print axioms selectedValid
#print axioms blockedSingle
end Erdos151.Cap21.Limit.Sorted
