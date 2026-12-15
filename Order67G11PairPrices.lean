/-! Local checks for an edge-count bound with a degree weight.
The two natural multipliers price one and two neighbourhood deletions.
The four signed multipliers price identities, including the count of
common neighbours on a nonedge. -/
namespace Erdos151.Order67.G11.Pair

structure Rate where
  edge : Int
  nonedge : Int
  common : Int
  degree : Int
  one : Nat
  two : Nat
  deriving Inhabited

structure Book where
  scale : Nat
  base : Int
  slope : Int
  rate : Nat → Rate

structure Problem where
  cap : Nat
  order : Nat
  edges : Nat
  first : List Nat
  second : List Nat

namespace Problem

def size (p : Problem) (i : Nat) := p.order - 1 - i

def floor (p : Problem) (i : Nat) := (p.first[p.size i]?).getD 10000

def penalty (p : Problem) (i r : Nat) :=
  r^2 + (p.second[p.size i - 1 - r]?).getD 10000

def vertex (p : Problem) (b : Book) (i : Nat) : Int :=
  let k := b.rate i
  b.base + b.slope * i - k.edge * i - k.nonedge * p.size i -
    k.degree * (2*(p.edges : Int) - i) +
    (k.one : Int) * ((p.floor i : Int) - p.edges) -
    (k.two : Int) * p.size i * p.edges

def adjacent (p : Problem) (b : Book) (i j : Nat) : Int :=
  let k := b.rate i
  k.edge - k.common * ((j : Int) - 1) + k.degree * j +
    (k.one : Int)*j + (k.two : Int) * p.size i * j

def distant (p : Problem) (b : Book) (i j c : Nat) : Int :=
  let k := b.rate i
  k.nonedge + k.common * c + k.degree * j + (k.two : Int) * p.penalty i (j-c)

def checkPairs (p : Problem) (b : Book) (i j : Nat) : Bool :=
  (decide (i = 0 ∨ j = 0 ∨
      0 ≤ p.adjacent b i j + p.adjacent b j i)) &&
  (List.range (min i j + 1)).all fun c =>
    decide (p.cap ≤ i-c ∨ p.cap ≤ j-c ∨
      0 ≤ p.distant b i j c + p.distant b j i c)

def checkRoot (p : Problem) (b : Book) (w : Nat → Nat) (i : Nat) : Bool :=
  if p.floor i ≤ p.edges then
    decide ((b.scale : Int) * w i ≤ p.vertex b i) &&
    (List.range (p.cap+1)).all fun j =>
      if p.floor j ≤ p.edges then p.checkPairs b i j else true
  else true

def verify (p : Problem) (b : Book) (w : Nat → Nat) (target : Nat) : Bool :=
  decide (0 < b.scale ∧ b.base * p.order + b.slope * (2*(p.edges : Int)) <
    (b.scale : Int) * ((target : Int)+1)) &&
  (List.range (p.cap+1)).all (p.checkRoot b w)

end Problem
end Erdos151.Order67.G11.Pair
