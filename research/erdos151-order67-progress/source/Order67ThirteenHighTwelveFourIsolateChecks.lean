import Order67ThirteenHighTwelveNineConeBlocks

/-! Floor traces on a nine-vertex atlas graph with three marks and an isolated tenth high. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def firstMarkReplay (outside : Array Nat) (pick : Nat) : Bool :=
  let a := nineDirectRows outside 0
  let marks : Nat := 3584
  let initial := Array.ofFn (fun j : Fin 13 =>
    let d := pop13 (row a j)
    if marks.testBit j then 8 else min (7+d) (if d<5 then 9 else if d<7 then 10 else 11))
  let c := capsAfter (fun a c => positiveFastRootWindow a c marks) a (packedSteps 8 pick) initial
  decide (row c 9 < 8)

def FirstMarkInterval (a b : Nat) : Prop :=
  ∀ k : Fin 1897, a ≤ k.val → k.val < b → ∃ p, firstMarkReplay (nineExpectedRows k) p = true

theorem first_mark_interval_of_picks (a n : Nat) (picks : Array Nat)
    (h : (List.range n).all (fun j => firstMarkReplay (nineExpectedRows (a+j)) (picks[j]?.getD 0)) = true) :
    FirstMarkInterval a (a+n) := by
  intro k hLo hHi
  let j := k.val-a
  have hj : j<n := by dsimp [j]; omega
  have hk : a+j=k.val := by dsimp [j]; omega
  refine ⟨picks[j]?.getD 0,?_⟩
  have hc := List.all_eq_true.mp h j (List.mem_range.mpr hj)
  change firstMarkReplay (nineExpectedRows (a+j)) (picks[j]?.getD 0) = true at hc
  rwa [hk] at hc

theorem first_mark_intervals_join {a b c : Nat} (h₁ : FirstMarkInterval a b) (h₂ : FirstMarkInterval b c) :
    FirstMarkInterval a c := by
  intro k ha hc
  by_cases hb : k.val<b
  · exact h₁ k ha hb
  · exact h₂ k (by omega) hc

#print axioms first_mark_interval_of_picks
#print axioms first_mark_intervals_join
end Erdos151.Order67.RankTwelveSupport
