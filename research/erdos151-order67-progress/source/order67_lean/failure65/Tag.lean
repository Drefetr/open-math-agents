import order67_lean.failure65.Transport

/-! Encode a multiset of local triples by an additive natural number.
Only preservation under transport is needed. Collisions can only weaken
the numerical rejection test. -/

namespace Erdos151.Order67.Failure

def tag (l : Bool) (a b : Nat) : Nat :=
  1 <<< (3 * ((if l then 1 else 0) + 2*a + 12*b))

def sig (c L : Nat) (i : Fin 11) : Nat :=
  ((List.finRange 11).map (fun j => if (row c i).testBit j.val then
    tag (L.testBit j.val) (pop (row c i &&& row c j))
      (pop (row c i &&& row c j &&& L)) else 0)).sum

end Erdos151.Order67.Failure
