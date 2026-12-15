import Order67G11CoreExcessCheck

/-! A local upper bound counts an edge at full weight when it has one
support, and half weight per support when it has more. The lower bound
uses triples that force support of one of two possible edges. -/
namespace Erdos151.Order67.G11.ZeroCover
open G11Core G11Core.Nine

abbrev Link (n : Nat) := Fin n → Fin n → Bool
abbrev Edge (n : Nat) := Fin n × Fin n

variable {n : Nat}

def adj (n code : Nat) : Link n := fun i j => i != j && atBit code i j

def sublists {α : Type} : List α → List (List α)
  | [] => [[]]
  | a :: xs => let tail := sublists xs
               tail ++ tail.map (List.cons a)

def edges (g : Link n) := (Excess.pairs n).filter fun e => g e.1 e.2

def within (xs : List (Fin n)) (e : Edge n) := xs.contains e.1 && xs.contains e.2

def triangle (g : Link n) (xs : List (Fin n)) : Bool :=
  xs.any fun i => xs.any fun j => g i j && xs.any fun k => g i k && g j k

def val (w : Nat) (e : Edge n) := (w >>> (6*idx e.1 e.2)) % 64

def localTest (g : Link n) (w : Nat) : Bool :=
  (sublists (List.finRange n)).all fun J =>
    triangle g J ||
      let E := (edges g).filter (within J)
      (sublists E).all fun R =>
        let cost := (E.map fun e => if R.contains e then val w e else 2*val w e).sum
        (sublists J).any fun U =>
          (decide (4 ≤ U.length) || decide (cost ≤ 48*U.length)) &&
          R.all fun e => !(within U e)

def allowed (g : Link n) (i j : Fin n) :=
  !(g i j) || (List.finRange n).any fun k => g i k && g j k

def needs (g : Link n) (i j k : Fin n) :=
  i != j && i != k && j != k && !(g j k) && allowed g i j && allowed g i k

def revenue (g : Link n) (w claim : Nat) : Nat :=
  ((edges g).map fun e => if atBit claim e.1 e.2 then val w e else 0).sum

inductive Plan (n : Nat) where
  | one (i j k : Fin n) (next : Plan n)
  | either (i j k : Fin n) (left right : Plan n)
  | use (w : Nat)
  | save (mask : Nat)

def inspect (g : Link n) (ws extra : List Nat) (bound claim : Nat) : Plan n → Bool
  | .one i j k next =>
    needs g i j k && !(g i k) && inspect g ws extra bound (put claim i j) next
  | .either i j k left right =>
    needs g i j k && inspect g ws extra bound (put claim i j) left &&
      inspect g ws extra bound (put claim i k) right
  | .use w => ws.contains w && decide (24*bound < revenue g w claim)
  | .save mask => extra.contains mask &&
    (List.finRange n).all fun i => (List.finRange n).all fun j =>
      !(atBit mask i j) || atBit claim i j

def check (n code bound : Nat) (ws extra : List Nat) (plan : Plan n) :=
  ws.all (localTest (adj n code)) && inspect (adj n code) ws extra bound 0 plan

end Erdos151.Order67.G11.ZeroCover
