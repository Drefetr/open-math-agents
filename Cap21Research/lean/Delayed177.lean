import SplitTrial
import Split177

/-! A separate diagnostic on the broader g ≤ 8 selection. Keep the
    delayed contacts in both inequalities. This test is independent of
    the q = 8 branch prices and does not enter their obstruction. -/
namespace Erdos151.PriceCheck.Paired.Live.Split
open Erdos151.Adaptive Erdos151.Adaptive.Component
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Nine (selectedLoss selectedExcess selectedBoundary)
open scoped Classical

/-- Scale all masses by D. The count itself stays integral. The delayed
    term d is in numerator units and z is twice the missed contacts. -/
def canCount (D F B S z O P : ℤ) : Prop :=
  ∃ (l : ℕ) (d : ℤ), 0 ≤ d ∧ d ≤ S ∧
    10*(l:ℤ)*D + 2*d ≤ 2*(B+S+P) + z ∧
    2*F ≤ 22*(l:ℤ)*D + 2*O + 2*d + z

/-- On actual graph records, the same bounds hold for the g ≤ 8
    selector. The boundary used by the checker is an upper bound. -/
theorem delayed_record {M : Model} {G : SimpleGraph (Fin M.n)}
    {T : Finset (Fin M.n)} {z : Fin M.n} {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p : ℤ}
    (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c) :
    let v := fun i => graphDegree (side (untrimmed good) i)
    let t := Trial.record G T z D v
    let rows := T.erase z ∩ activeSet G
    let pick := Stage.chosen true
    canCount 1
      (∑ y ∈ rows, selectedLoss pick (cutRow G y) (degrees v y) (label G T z y))
      (∑ y ∈ rows, selectedBoundary pick (cutRow G y) (degrees v y) (label G T z y))
      (∑ y ∈ rows, selectedExcess pick (cutRow G y) (degrees v y) (label G T z y))
      t.seven.slack2 (∑ x ∈ univ \ T.erase z, max 0 (8+t.e x-11))
      (∑ x ∈ univ \ T.erase z, max 0 (t.e x-11)) := by
  intro v t rows pick
  have off (x d u) : pick x d u = true → u.onSet = 0 :=
    fun h => of_decide_eq_true (Bool.and_eq_true_iff.mp h).1
  obtain ⟨U,u,_,excess,loss,box⟩ := Nine.survivor_selection (M:=M) pick off s good
  obtain ⟨pos,le,hi,lo⟩ := count_contracts h4 u s 11
  have slack : t.seven.slack2 = _ := Trial.slack_record s good
  have e (x) : t.e x = extraAt G (D x) x := rfl
  dsimp only [v,rows] at box ⊢
  rw [loss,excess,slack]
  simp only [e]
  refine ⟨layerCount G U (univ \ T.erase z) D,_,pos,le,?_,?_⟩
  · linear_combination 2*hi + 2*box
  · linear_combination 2*lo

#print axioms delayed_record
end Erdos151.PriceCheck.Paired.Live.Split

namespace Erdos151.Cap21.Limit.LiveCell
open Erdos151.PriceCheck.Paired.Live.Split (canCount)

def delayedTotals (L : Profile) (U : Entries) :=
  let (_,f,b,s,z) := stageTotals true L U
  let (_,_,_,_,o,p) := splitTotals L U
  (f,b,s,z,o,p)

def delayedOK (D : ℤ) (L : Profile) (U : Entries) :=
  let (f,b,s,z,o,p) := delayedTotals L U
  canCount D f b s z o p

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem delayedData177 :
    delayedTotals Split177Hosts Split177Entries = (645,180,109,4,3,0) ∧
    delayedTotals SplitWide177Hosts SplitWide177Entries = (1036,288,182,0,3,0) ∧
    delayedTotals SplitFive177Hosts SplitFive177Entries = (797,208,153,0,3,0) := by
  decide +kernel

theorem delayedRejects177 :
    ¬ delayedOK 20 Split177Hosts Split177Entries ∧
    ¬ delayedOK 32 SplitWide177Hosts SplitWide177Entries ∧
    ¬ delayedOK 24 SplitFive177Hosts SplitFive177Entries := by
  obtain ⟨a,b,c⟩ := delayedData177
  simp only [delayedOK,a,b,c,canCount]
  refine ⟨?_,?_,?_⟩ <;> rintro ⟨l,d,h₁,h₂,h₃,h₄⟩ <;> omega

#print axioms delayedData177
#print axioms delayedRejects177
end Erdos151.Cap21.Limit.LiveCell
