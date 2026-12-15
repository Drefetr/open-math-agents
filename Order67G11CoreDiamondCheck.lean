import Order67G11CoreExcessCheck

/-! Four degree-eight vertices induce a diamond with central edge x-y.
The centre states use five bits, the two leaf states four bits each.
Bits record colours to exterior common neighbours in disjoint slots per
internal edge. Empty slots may use either colour. -/
namespace Erdos151.Order67.G11Core.Diamond
open Excess

abbrev V := Fin 8
abbrev Rel := V → V → Bool
abbrev Pin := V × Nat
abbrev Edge := V × V

def anyBits {α : Type} (L : List α) (f : α → Nat) :=
  L.foldr (fun x a => f x ||| a) 0

def allBits {α : Type} (L : List α) (f : α → Nat) (full : Nat) :=
  L.foldr (fun x a => f x &&& a) full

def pack (L : List Nat) (f : Nat → Bool) :=
  anyBits L fun i => if f i then 2^i else 0

def full := 2^512-1

/-- Bit t of stripe i records the colour of exterior edge i in assignment t. -/
def bankOK (bank : List Nat) := (List.range 9).all fun i =>
  (List.range 512).all fun t => (bank[i]?.getD 0).testBit t == t.testBit i

def allowed (bank : List Nat) (E : List Edge) (s : Nat) :=
  allBits E.zipIdx (fun e =>
    let u := s.testBit e.1.1.val
    let v := s.testBit e.1.2.val
    let b := bank[e.2]?.getD 0
    if u != v then full else if u then full ^^^ b else b) full

def subword (P : List Pin) (s : Nat) :=
  anyBits P fun p => if s.testBit p.1.val then 2^p.2 else 0

def extEdges (A : Rel) (B : List V) :=
  (pairs 8).filter (fun p => !(B.contains p.1) && !(B.contains p.2) && A p.1 p.2)

def words (B : List V) := (List.range 256).filter (fun s => B.all fun i => !(s.testBit i.val))

def make (bank : List Nat) (E : List Edge) (B : List V) :=
  (words B).map (fun s => (s,allowed bank E s))

def available (input : List (Nat × Nat)) (P : List Pin) (r : Nat) :=
  let mask := anyBits P (fun p => 2^p.2)
  let data := input.map fun p => (subword P p.1,p.2)
  (List.range r).map fun a => anyBits data fun t =>
    if (a &&& mask) == t.1 then t.2 else 0

def covered (catalogue : List (List Nat)) (avail : List Nat) :=
  anyBits catalogue (fun row => allBits row (fun i => avail[i]?.getD 0) full) == full

def ports (A : Rel) (B : List V) (i : V) := (List.finRange 8).filter
  fun j => !(B.contains j) && A i j

def choices (L : List V) := if L.isEmpty then [0] else L

def pins (L : List V) (a : V) (k : Nat) :=
  L.map fun x => (x, if x == a then k else k+1)

def shape (bank : List Nat) (catalogue : List (List Nat)) (A : Rel)
    (B : List V) (P : List Pin) (x y : V) (k r : Nat) :=
  let E := extEdges A B
  let input := make bank E B
  let L := ports A B x
  let R := ports A B y
  decide (E.length ≤ 9) &&
    (choices L).all fun a => (choices R).all fun b =>
      covered catalogue (available input (P ++ pins L a k ++ pins R b (k+2)) r)

def entry (bank : List Nat) (X Z : List (List Nat)) (A : Rel) (i j : V) :=
  !(A i j) || decide (4 ≤ deg A i) || decide (4 ≤ deg A j) ||
    (shape bank Z A [i,j] [] i j 0 16 &&
    (List.finRange 8).all (fun k =>
      j == k || !(A i k) || decide (4 ≤ deg A k) ||
        shape bank X A [i,j,k] ((ports A [i,j,k] i).map (fun t => (t,0))) j k 1 32))

def localOK (bank : List Nat) (X Z : List (List Nat)) (A : Rel) :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j => entry bank X Z A i j

def bit (a i : Nat) := a.testBit i
def ok (x y z : Bool) := x != y || y != z
def colors := [false,true]

/-- A leaf can choose colours p and q for the two edges to the centres. -/
def joins (t u v i j : Nat) (p q r : Bool) :=
  ok p q r &&
    ok p (bit t 0) (bit u i) && ok p (bit t 1) (bit u (i+1)) &&
    ok q (bit t 2) (bit v j) && ok q (bit t 3) (bit v (j+1))

def leafCode (a b k : Nat) (r : Bool) :=
  ((a >>> k) % 4) + 4*((b >>> k) % 4) + 16*r.toNat

def covers (row : List Nat) (mask : Nat) :=
  (List.range 4).all fun a => (List.range 4).all fun b => colors.all fun r =>
    mask.testBit (a + 4*b + 16*r.toNat) ||
      row.any (fun t => colors.any fun p => colors.any fun q => joins t a b 0 0 p q r)

def leafOK (Z : List (List Nat)) (F : List Nat) :=
  Z.all fun row => F.any (covers row)

def B (F : List Nat) (i : Nat) := F[i]?.getD 0

def wins (F : List Nat) (a b i j : Nat) (r : Bool) :=
  ok r (bit a 0) (bit b 0) && !((B F i).testBit (leafCode a b 1 r)) &&
    !((B F j).testBit (leafCode a b 3 r))

def row (F : List Nat) (a : Nat) :=
  pack (List.range 3200) fun z =>
    colors.any fun r => wins F a (z/100) (z%100/10) (z%10) r

def line (rows : List Nat) (X : List (List Nat)) (L : List Nat) :=
  let m := anyBits L (fun a => rows[a]?.getD 0)
  X.all fun R => (anyBits R (fun b => m >>> (100*b)) &&& (2^100-1)) == (2^100-1)

def centerOK (X : List (List Nat)) (F : List Nat) :=
  let rows := (List.range 32).map (row F)
  decide (F.length ≤ 10) &&
    (X.all fun L => L.all fun b => decide (b < 32)) &&
    (X.all fun L => line rows X L)

end Erdos151.Order67.G11Core.Diamond
