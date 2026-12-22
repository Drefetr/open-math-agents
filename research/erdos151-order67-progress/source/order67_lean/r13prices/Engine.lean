import order67_lean.r13prices.Digits

/-! A dictionary keyed by twelve-bit indices. The complete token occupies
the high part of each 72-bit word. Cached arithmetic is checked separately
and has no effect on admission to the decoded list. -/
namespace Erdos151.Order67.R13
open Exterior41

structure Deck where
  degree : Nat
  size : Nat
  table : Nat

structure Block where
  count : Nat
  bits : Nat

def Deck.atIndex (s : Deck) (i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight s.table (Nat.mul i 72)) 4722366482869645213696

def Deck.words (s : Deck) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, x => s.atIndex (Nat.mod x 4096) :: s.words n (Nat.shiftRight x 12)

def Deck.row (s : Deck) (x : Nat) : Row :=
  (s.degree, (s.words s.degree x).map token)

def Deck.width (s : Deck) := 12 * s.degree

def Deck.decode (s : Deck) : Nat → Nat → List Row
  | 0, _ => []
  | n+1, x => s.row (Nat.mod x (2^s.width)) :: s.decode n (Nat.shiftRight x s.width)

def Deck.rows (s : Deck) (b : Block) : List Row := s.decode b.count b.bits

def Deck.expand (s : Deck) (bs : List Block) : List Row := bs.flatMap s.rows

def Deck.wordTest (s : Deck) (r : Rate) (i : Nat) : Bool :=
  let w := s.atIndex i
  let t := token w
  decide ((other t ≤ 4 ∧ 2 ≤ common t ∧ common t ≤ min (s.degree - 8) (other t) + 4) ∧
    w % 68719476736 ≤ 4294967296 ∧
    w / 68719476736 % 2 = common t % 2 ∧
    ((w % 68719476736 : Nat) : Int) =
      1073741824 + C * (common t : Int) + charge r s.degree t)

def Deck.testRange (s : Deck) (r : Rate) (start : Nat) : Nat → Bool
  | 0 => true
  | n+1 => s.wordTest r (start+n) && s.testRange r start n

/-- Traversal in increasing position order, retaining equal tokens.
The last comparison tests the low field and the parity bit together. -/
def Deck.checkRow (s : Deck) : Nat → Nat → Nat → Nat → Bool
  | 0, _, a, _ => Nat.ble (Nat.mod a 137438953472) (limit s.degree)
  | n+1, x, a, p =>
    let i := Nat.mod x 4096
    let w := s.atIndex i
    let t := token w
    Nat.ble (Nat.succ i) s.size && Nat.ble p t &&
      s.checkRow n (Nat.shiftRight x 12) (Nat.add a w) t

def Deck.scan (s : Deck) : Nat → Nat → Bool
  | 0, x => Nat.beq x 0
  | n+1, x => s.checkRow s.degree (Nat.mod x (2^s.width)) 0 0 &&
      s.scan n (Nat.shiftRight x s.width)

def Deck.check (s : Deck) (b : Block) := s.scan b.count b.bits

def Valid (r : Rate) (x : Row) : Prop :=
  8 ≤ x.1 ∧ x.1 ≤ 12 ∧ x.2.length = x.1 ∧ x.2.Pairwise (· ≤ ·) ∧
  (∀ t ∈ x.2, tokenOK x.1 t) ∧ links x.2 % 2 = 0 ∧
  A + C * (links x.2 - 3 * (x.1 : Int)) + net r x.1 x.2 ≤ 0

def Sound (r : Rate) (xs : List Row) : Prop := ∀ x ∈ xs, Valid r x

end Erdos151.Order67.R13
