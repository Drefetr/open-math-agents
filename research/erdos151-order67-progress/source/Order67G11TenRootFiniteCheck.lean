import Order67G11ZeroCheck

/-! Finite certificates for the support cost and total incidence of a link.
A split asks whether a given edge has at least two actual supporting anchors.
Prices have denominator 4096 and are stored in fourteen-bit fields. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten.Finite
open ZeroCover G11Core.Nine

variable {n : Nat}

def price (w : Nat) (e : Edge n) := (w >>> (14*idx e.1 e.2)) % 16384

def due (w : Nat) (E R : List (Edge n)) :=
  (E.map fun e => if R.contains e then price w e else 2*price w e).sum

def allowedRow (on off E R : List (Edge n)) :=
  E.all fun e => (!(on.contains e) || R.contains e) && (!(off.contains e) || !(R.contains e))

def priced (g : Link n) (on off : List (Edge n)) (inc : Bool) (w : Nat) : Bool :=
  (sublists (List.finRange n)).all fun J =>
    triangle g J ||
      let E := (edges g).filter (within J)
      (sublists E).all fun R =>
        !(allowedRow on off E R) ||
        let fee := due w E R
        (sublists J).any fun U =>
          (decide (4 ≤ U.length) ||
            decide (fee ≤ 8192 * (if inc then J.length else U.length))) &&
          R.all fun e => !(within U e)

def earns (g : Link n) (bits : Nat) (on : List (Edge n)) (w : Nat) :=
  ((edges g).map fun e => if atBit bits e.1 e.2 || on.contains e then price w e else 0).sum

inductive Dual (n : Nat) where
  | leaf (w : Nat)
  | branch (e : Edge n) (yes no : Dual n)

def audit (g : Link n) (bits : Nat) (inc : Bool) (goal : Nat)
    (on off : List (Edge n)) : Dual n → Bool
  | .leaf w => decide (4096 * (goal-1) < earns g bits on w) && priced g on off inc w
  | .branch e yes no => audit g bits inc goal (e::on) off yes &&
      audit g bits inc goal on (e::off) no

def twice (g : Link n) (bits : Nat) (i : Fin n) :=
  (List.finRange n).any fun j => atBit bits i j && g i j &&
    (List.finRange n).any fun k => atBit bits i k && g i k && g j k

def full (g : Link n) (bits : Nat) := (List.finRange n).all (twice g bits)

def dense (g : Link n) :=
  (List.finRange n).all fun i => decide (3 ≤ ((List.finRange n).filter (g i)).length)

structure Claim (n : Nat) where
  bits : Nat
  cost : Dual n
  total : Dual n

def Claim.valid (g : Link n) (p : Claim n) : Bool :=
  if n = 6 then
    decide (4 ≤ ((List.finRange n).filter (twice g p.bits)).length) &&
      ((full g p.bits && dense g) || audit g p.bits false 8 [] [] p.cost)
  else
    full g p.bits &&
      audit g p.bits false (if n = 7 then 12 else 14) [] [] p.cost &&
      audit g p.bits true (if n = 7 then 16 else 21) [] [] p.total

structure Cert (n : Nat) where
  code : Nat
  claims : List (Claim n)
  plan : Plan n

def Cert.valid (p : Cert n) : Bool :=
  check n p.code 201 [] (p.claims.map Claim.bits) p.plan &&
    p.claims.all (Claim.valid (adj n p.code))

end Erdos151.Order67.G11.PureAnchor.Ten.Finite
