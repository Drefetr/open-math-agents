import Init

/-!
An integer payment19 certificate for the adaptive walk at cap 18.
The two branches track whether or not a minimum-shortfall erasure
was terminal at the last bad remainder. Each division rounds down.
-/
namespace Erdos151.Cap18

def branchPay19 (b : Int) : Nat → Nat → Int
  | s, 0 => if b = 16 then 1672 else 1264 + 912 / (s : Int)
  | s, k+1 =>
    let l : Int := k + 20
    let S : Int := s
    let B := b + 8*((k : Int)+1)
    56*l + (l*branchPay19 b (s-1) k + 36*((S+l)*B+8*l*S)/S)/(l-1)

def payment19 (s k : Nat) : Int :=
  let l : Int := (k : Int)+19
  let gap := s - (k+19)
  min (branchPay19 16 s k) (branchPay19 24 s k) -
    360*(min k (gap/11) : Nat) - 8*l*(min k (gap/18) : Nat)

end Erdos151.Cap18
