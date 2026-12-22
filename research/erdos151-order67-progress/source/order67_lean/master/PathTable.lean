import order67_lean.master.PathSender

/-! All labelled six-vertex residuals are represented simultaneously by
the bits of natural numbers. A seventh distinguished vertex contributes
one fixed neighbourhood. Each recipe supplies a potential head for each
position. A missing edge means that its source stays headless. -/
namespace Erdos151.Order67.Master.Heads

abbrev I := Fin 7

def all := List.finRange 7

def pairs := all.flatMap fun i => (all.filter fun j => i < j).map fun j => (i,j)
def triples := pairs.flatMap fun (i,j) => (all.filter fun k => j < k).map fun k => (i,j,k)
def quads := triples.flatMap fun (i,j,k) => (all.filter fun l => k < l).map fun l => (i,j,k,l)

def big : Nat := (1 <<< 32768) - 1

def plane (k : Nat) : Nat → Nat
  | 0 => 0
  | t+1 =>
    let a := plane k t
    if k = t then ((1 <<< (1 <<< t)) - 1) <<< (1 <<< t)
    else a ||| (a <<< (1 <<< t))

def index (i j : I) := (i.val - 1)*(12-i.val)/2 + j.val - (i.val+1)

def entry (d : Nat) (i j : I) : Nat :=
  if i = j then 0
  else if i = 0 then (if d.testBit (j.val-1) then big else 0)
  else if j = 0 then (if d.testBit (i.val-1) then big else 0)
  else if i < j then plane (index i j) 15 else plane (index j i) 15

def union {α : Type} (xs : List α) (p : α → Nat) : Nat :=
  xs.foldr (fun x m => p x ||| m) 0

def four (d : Nat) : Nat :=
  let a := entry d
  union quads fun (i,j,k,l) => a i j &&& a i k &&& a i l &&& a j k &&& a j l &&& a k l

def head (p : Nat) (i : I) : I :=
  ⟨((p >>> (3*i.val)) &&& 7) % 7, Nat.mod_lt _ (by decide)⟩

def picked (p : Nat) (i j : I) := head p i == j || head p j == i

def mono (d p : Nat) : Nat :=
  let a := entry d
  union triples fun (i,j,k) =>
    if (picked p i j == picked p j k) && (picked p j k == picked p i k)
    then a i j &&& a i k &&& a j k else 0

def clash (d p : Nat) : Nat :=
  let a := entry d
  union pairs fun (i,j) =>
    let u := head p i
    let v := head p j
    if picked p i j || u == i || v == j then 0
    else a i j &&& a i u &&& a j v &&& (big ^^^ (a i v ||| a j u))

def check (d : Nat) (target : I) (ps : List Nat) : Bool :=
  big == four d ||| union ps (fun p =>
    if head p 0 == target then big ^^^ (mono d p ||| clash d p) else 0)

end Erdos151.Order67.Master.Heads
