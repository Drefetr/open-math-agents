import Order67G11ElevenRootFiniteCheck

/-! On five vertices all sites must occur. In the triangle-free case a
collision must also occur, furnishing two directional separation demands.
The additional demands guide the search only after ordinary edge tickets. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven.Five
open ZeroCover

def sites := List.finRange 5

def both (i j : Fin 5) (r : Row 5) := r.J.contains i && r.J.contains j
def apart (i j : Fin 5) (r : Row 5) := r.J.contains i && !(r.J.contains j)
def countAt (R : List (Row 5)) (i : Fin 5) := (R.map fun r => if r.J.contains i then 1 else 0).sum

def cand (g : Link 5) (R : List (Row 5)) (i j : Fin 5) :=
  g i j && R.any (both i j) && R.any (apart i j) && R.any (apart j i)

def pairs5 : List (Edge 5) := sites.flatMap fun i => sites.map fun j => (i,j)

def candidates (g : Link 5) (R : List (Row 5)) :=
  pairs5.filter fun e => cand g R e.1 e.2

def twoAt (E : List (Edge 5)) :=
  E.any fun a => E.any fun b => a.1 != b.1 && a.1 != b.2 && a.2 != b.1 && a.2 != b.2

def bonusAt (g : Link 5) (R : List (Row 5)) :=
  (11-R.length == 7) && sites.any fun i =>
    countAt R i == 2 && (sites.filter (g i)).length == 2 &&
      sites.all fun j => !(cand g R i j)

def toll (g : Link 5) (twice : Nat) (r : Row 5) :=
  max (if r.m == 1 then if triangle g sites then 2 else 3 else 0)
    (sites.filter (forcedAt g twice r)).length

def finish (g : Link 5) (s : State 5) :=
  !s.tickets.isEmpty ||
  sites.any (fun z => s.picked.all fun r => !(r.J.contains z)) ||
  let I := (s.picked.map (fun r => r.J.length)).sum
  let p := (s.picked.map (toll g s.twice)).sum
  let f := 11 - s.picked.length
  let e := degreeSum g + I + p
  let E := candidates g s.picked
  decide (65 < e + 5*f) ||
  decide (2*65 + 8*(11-f) + 3 < 2*e + 14*f + I) ||
  (!(twoAt E) && decide (65 < e + 6*f)) ||
  (E.isEmpty && decide (65 < e + 7*f)) ||
  (decide (2*65 + 8*(11-f) + 3 < 2*e + 14*f + I + 2) && bonusAt g s.picked)

abbrev Request := Row 5 → Bool

def visit : List Request := sites.map fun i r => r.J.contains i

def ask (i j : Fin 5) : List Request := both i j :: apart i j :: apart j i :: visit

def more (L : List Request) (s : State 5) : List Request :=
  if s.tickets.isEmpty then L.filter (fun f => !(s.picked.any f)) else []

def allowed (L : List Request) (s : State 5) (r : Row 5) : Bool :=
  s.useful r && match more L s with
    | [] => true
    | f :: _ => f r

def test (g : Link 5) (L : List Request) (d : Deck 5) : Nat → State 5 → Bool
  | 0, s => decide (s.left = 0) && finish g s
  | fuel+1, s =>
    if s.left == 0 then finish g s
    else (options d s).all fun r => !(allowed L s r) || test g L d fuel (s.take r)

def verify (g : Link 5) (L : List Request) (bits : Nat) :=
  test g L (deck g) 6 (start g bits 6)

structure Certificate where
  code : Nat
  bits : List Nat
  plan : Plan 5

def Certificate.valid (p : Certificate) :=
  check 5 p.code 6 [] p.bits p.plan && p.bits.all (verify (adj 5 p.code) visit)

end Erdos151.Order67.G11.PureAnchor.Eleven.Five
