import Order67ThirteenHighTwelveProfileWordRow

namespace Erdos151.Order67.RankTwelveProfile
open RankTwelveWord

/-- At a support, rule out an extra low at every root. At root zero check the marked
discard, and at the designated roots check containment and zero low excess. -/
def dropScanAt (p : Profile) (columns : List (Nat × Nat)) (s : Nat) : Bool :=
  if !independent p.rows s then true else
  let score := probeScore p s
  let spent := probeExcess p s
  let w := pop13 s
  (List.range 13).all fun i =>
    if s.testBit i then true else
    let b := row p.grades i
    let d := pop13 (row p.rows i)
    let t := pop13 (row p.rows i &&& s)
    (List.range 4).all fun j =>
      let n := 9+j
      let budget := rawRowBudget w d t score spent b
      !budget 1 n 0 && (!budget 0 n 0 ||
        ((!decide (i=0) || (decide (w=6 ∧ 5≤b-(n-b)-t ∧ s &&& 7 ≠ 0) && !budget 0 n 1)) &&
        columns.all (fun c => !decide (i=c.1) || (decide (s &&& c.2=c.2) && !budget 0 n 1))))

def DropInterval (p : Profile) (cols : List (Nat × Nat)) (lo hi : Nat) : Prop :=
  ∀ s : Nat, lo ≤ s → s < hi → dropScanAt p cols s = true

theorem drop_interval_of_check (p : Profile) (cols : List (Nat × Nat)) (lo n : Nat)
    (h : (List.range n).all (fun j => dropScanAt p cols (lo+j)) = true) : DropInterval p cols lo (lo+n) := by
  intro s hlo hhi
  have hh := List.all_eq_true.mp h (s-lo) (List.mem_range.mpr (by omega))
  change dropScanAt p cols (lo+(s-lo))=true at hh
  rwa [show lo+(s-lo)=s by omega] at hh

theorem drop_interval_join {p : Profile} {cols : List (Nat × Nat)} {a b c : Nat}
    (h₁ : DropInterval p cols a b) (h₂ : DropInterval p cols b c) : DropInterval p cols a c := by
  intro s ha hc
  by_cases hb : s<b
  · exact h₁ s ha hb
  · exact h₂ s (by omega) hc

#print axioms drop_interval_of_check
#print axioms drop_interval_join
end Erdos151.Order67.RankTwelveProfile
