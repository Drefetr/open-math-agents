import Order67ThirteenHighTwelveWordRootCheck

/-! Integer-only data and grading steps for certified maximum-cut traces. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def wordInitialCap (d : ℕ) : ℕ := min (7 + d) (if d ≤ 2 then 8 else if d ≤ 4 then 9 else 10)

def capArray (r : ℕ) (a : Array ℕ) : Array ℕ :=
  Array.ofFn (fun i : Fin 13 =>
    let c := wordInitialCap (pop13 (row a i))
    if r ≤ i.val then min 9 c else c)

abbrev RootTest := Array ℕ → Array ℕ → ℕ → ℕ → Bool

def lowerWord (check : RootTest) (a c : Array ℕ) (i : Fin 13) : Array ℕ :=
  if 7 ≤ row c i ∧ check a c i (row c i) = false then
    Array.ofFn (fun j : Fin 13 => if j = i then row c j - 1 else row c j)
  else c

def capsAfter (check : RootTest) (a : Array ℕ) : List (Fin 13) → Array ℕ → Array ℕ
  | [], c => c
  | i :: rest, c => capsAfter check a rest (lowerWord check a c i)

def eligibleLeaves (a c : Array ℕ) (s : ℕ) : ℕ :=
  sumBelow (fun j => if s.testBit j && (pop13 (row a j) == 1) && decide (8 ≤ row c j) then 1 else 0) 13

def cutAccept (a c : Array ℕ) (s : ℕ) : Bool :=
  maxOK a c s && decide (4 ≤ eligibleLeaves a c s) &&
  anyBelow (fun i => decide (10 ≤ row c i)) 13 &&
  !anyBelow (fun i => decide (row c i < max 6 (pop13 (row a i)))) 13

end Erdos151.Order67.RankTwelveSupport
