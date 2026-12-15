import Order67G11TenRootFiniteCheck

/-! Exact residual search on the six labelled vertices. Each outstanding
ticket is a mask of edges, one of which needs support at an unselected
anchor. Taking an anchor clears the tickets that it pays. Every set of
cost + 1 of its vertices must contain an edge in another anchor. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open ZeroCover G11Core.Nine

variable {n : Nat}

def pack : List (Edge n) → Nat
  | [] => 0
  | e :: es => 2 ^ idx e.1 e.2 ||| pack es

def mask (g : Link n) (U : List (Fin n)) := pack ((edges g).filter (within U))

structure Row (n : Nat) where
  J : List (Fin n)
  m : Nat
  give : Nat
  ask : List Nat

def row (g : Link n) (J : List (Fin n)) (m : Nat) : Row n :=
  ⟨J, m, mask g J, ((sublists J).filter fun U => U.length == m+1).map (mask g)⟩

def rows (g : Link n) : List (Row n) :=
  (sublists (List.finRange n)).flatMap fun J =>
    if triangle g J then [] else
    (([1,2,3] : List Nat).map (row g J)).filter fun r => !(r.ask.contains 0)

structure State (n : Nat) where
  left : Nat
  tickets : List Nat
  once : Nat
  twice : Nat
  picked : List (Row n)

def start (g : Link n) (bits budget : Nat) : State n :=
  ⟨budget, ((edges g).filter fun e => atBit bits e.1 e.2).map (fun e => 2 ^ idx e.1 e.2),
   0, 0, []⟩

def State.take (s : State n) (r : Row n) : State n :=
  ⟨s.left - r.m, (s.tickets.filter fun t => t &&& r.give == 0) ++
     (r.ask.filter fun t => t &&& s.once == 0),
   s.once ||| r.give, s.twice ||| (s.once &&& r.give), r :: s.picked⟩

def State.useful (s : State n) (r : Row n) : Bool :=
  decide (r.m ≤ s.left) && match s.tickets with
    | [] => true
    | t :: _ => t &&& r.give != 0

def forcedAt (g : Link n) (twice : Nat) (r : Row n) (z : Fin n) :=
  !(r.J.contains z) && (sublists r.J).any fun U =>
    U.length == r.m && (mask g U &&& twice == 0) && U.all fun i => !(g z i)

def payAt (g : Link n) (twice : Nat) (r : Row n) :=
  r.J.length + max (if r.m == 1 then 3 else 0)
    ((List.finRange n).filter (forcedAt g twice r)).length

def unmatchedAt (g : Link n) (R : List (Row n)) (W : List (Fin n)) : Bool :=
  (W.length == 1 || W.length == 3) &&
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    !(W.contains i) || W.contains j || !(g i j) ||
    R.all (fun r => !(r.J.contains i) || r.J.contains j) ||
    R.all (fun r => !(r.J.contains j) || r.J.contains i)

def degreeSum (g : Link n) :=
  ((List.finRange n).map fun i => ((List.finRange n).filter (g i)).length).sum

def terminal (g : Link n) (W : List (Fin n)) (s : State n) : Bool :=
  !s.tickets.isEmpty ||
    (List.finRange n).any (fun z => s.picked.all fun r => !(r.J.contains z)) ||
    let sum := (s.picked.map (payAt g s.twice)).sum + degreeSum g
    let f := 11 - s.picked.length
    decide (78 < sum + 6*f) ||
      (decide (78 < sum + 7*f) && unmatchedAt g s.picked W)

structure Bucket (n : Nat) where
  allRows : List (Row n)
  small : List (Row n)
  single : List (Row n)

def bucket (L : List (Row n)) : Bucket n :=
  ⟨L, L.filter fun r => decide (r.m ≤ 2), L.filter fun r => r.m == 1⟩

def Bucket.get (b : Bucket n) (left : Nat) :=
  if left = 1 then b.single else if left = 2 then b.small else b.allRows

abbrev Deck (n : Nat) := List (Nat × Bucket n) × Bucket n

def deck (g : Link n) : Deck n :=
  let L := rows g
  (((edges g).map fun e =>
    let k := 2 ^ idx e.1 e.2
    (k, bucket (L.filter fun r => k &&& r.give != 0))), bucket L)

def options (d : Deck n) (s : State n) :=
  let t := s.tickets.headD 0
  let b := ((d.1.lookup t).getD d.2)
  b.get s.left

def solve (finish : State n → Bool) (choices : Deck n) : Nat → State n → Bool
  | 0, s => decide (s.left = 0) && finish s
  | fuel+1, s =>
    if s.left == 0 then finish s
    else (options choices s).all fun r => !(s.useful r) || solve finish choices fuel (s.take r)

inductive Alternative where
  | dual (d : Ten.Finite.Dual 6)
  | exactRows (W : List (Fin 6))

structure Case where
  bits : Nat
  how : Alternative

def Case.valid (g : Link 6) (p : Case) : Bool :=
  match p.how with
  | .dual d => Ten.Finite.audit g p.bits false 9 [] [] d
  | .exactRows W => W.Nodup && solve (terminal g W) (deck g) 8 (start g p.bits 8)

structure Entry where
  code : Nat
  cases : List Case
  plan : Plan 6

def Entry.valid (p : Entry) : Bool :=
  check 6 p.code 8 [] (p.cases.map Case.bits) p.plan &&
    p.cases.all (Case.valid (adj 6 p.code))

end Erdos151.Order67.G11.PureAnchor.Eleven
