import Order67RootedCutPairSearch
import Mathlib.Data.List.Sublists

/-! Test independent five-sets meeting the near side in three or four vertices. -/
namespace Erdos151.Order67

def rootedCutIndependentGroups (n k : Nat) (rows : Array Nat) : List (List (Fin n)) :=
  ((List.finRange n).sublistsLen k).filter fun group =>
    decide (group.toFinset.card = k) &&
      group.all (fun a => group.all fun b => !residualRootAdj rows a.val b.val)

def rootedCutGroupTouches {d s : Nat} (near : List (Fin d)) (far : List (Fin s))
    (masks : Nat → Nat) : Bool :=
  near.any (fun i => far.any fun j => (masks i.val).testBit j.val)

def rootedCutSingleIndependentCheck (s : Nat) (far : Array Nat) (mask : Nat) : Bool :=
  (rootedCutIndependentGroups s 4 far).all fun group => group.any fun j => mask.testBit j.val

def rootedCutLargeIndependentCheck (d s : Nat) (near far : Array Nat) (masks : Nat → Nat) : Bool :=
  [3, 4].all fun k => (rootedCutIndependentGroups d k near).all fun P =>
    (rootedCutIndependentGroups s (5 - k) far).all fun Q => rootedCutGroupTouches P Q masks

end Erdos151.Order67
