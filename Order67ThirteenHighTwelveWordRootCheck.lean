import Order67ThirteenHighTwelveWordScreen

/-! Numeric rejection of a proposed root grade using the exact width and shortage tests. -/
namespace Erdos151.Order67.RankTwelveWord

def roof (n : Nat) : Nat := match n with
  | 9 => 52 | 10 => 63 | 11 => 74 | 12 => 84 | _ => 0

def endpointAt (a cap : Array Nat) (x b s n : Nat) : Bool :=
  let u := n-b
  let t := pop13 (row a x &&& s)
  let w := pop13 s
  let q := b-u-t
  decide (b ≤ n ∧ w ≤ n ∧ pop13 (row a x) ≤ t+u ∧ w ≤ t+2*u ∧ q ≤ n-w) &&
    (n != 12 || decide (4 ≤ sumBelow (fun j =>
      if s.testBit j && (pop13 (row a j) == 1) && decide (8 ≤ row cap j) then 1 else 0) 13)) &&
    decide (roof n + max q (2-t) + sumBelow (fun j =>
      if s.testBit j then 7-(row cap j - pop13 (row a j))
      else if j = x then 0 else 2-pop13 (row a j &&& s)) 13 ≤ 5*n+26)

def rootAt (a cap : Array Nat) (x b s : Nat) : Bool :=
  !s.testBit x && independent a s && anyBelow (fun h => endpointAt a cap x b s (9+h)) 4

def rootWindow (a cap : Array Nat) (x b : Nat) : Bool := anyBelow (rootAt a cap x b) 8192

end Erdos151.Order67.RankTwelveWord
