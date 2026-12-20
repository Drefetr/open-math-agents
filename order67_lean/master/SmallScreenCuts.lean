import order67_lean.pathrank.Numbering

/-! A certificate for a forcing path. If both path edges are false, one
additional edge query determines a spoke colouring. Whichever answer
occurs, every monochromatic pair of spokes sits on a known link edge
of the opposite colour. This contradicts blocking with an empty schedule.
The first application is to links with independent light neighbours
of codegree at most three. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank

structure WordCut where
  path : Nat
  i : Nat
  j : Nat
  k : Nat
  u : Nat
  v : Nat
  low : Nat
  high : Nat

variable {rows : List Nat}
abbrev Slot (rows : List Nat) := Fin rows.length

def sameEdge {n : Nat} (a b x y : Fin n) : Bool :=
  (a == x && b == y) || (a == y && b == x)

def cutOK (i j k u v : Slot rows) (r : Bool) (s : Nat) : Bool :=
  (List.finRange rows.length).all fun a => (List.finRange rows.length).all fun b =>
    !(rows.get a).testBit b.val || s.testBit a.val != s.testBit b.val ||
      (s.testBit a.val && (sameEdge a b i j || sameEdge a b j k)) ||
      (s.testBit a.val != r && sameEdge a b u v)

def WordCut.valid (d : WordCut) (rows : List Nat) : Bool :=
  if h : d.i < rows.length ∧ d.j < rows.length ∧ d.k < rows.length ∧
      d.u < rows.length ∧ d.v < rows.length then
    let i : Slot rows := ⟨d.i,h.1⟩
    let j : Slot rows := ⟨d.j,h.2.1⟩
    let k : Slot rows := ⟨d.k,h.2.2.1⟩
    let u : Slot rows := ⟨d.u,h.2.2.2.1⟩
    let v : Slot rows := ⟨d.v,h.2.2.2.2⟩
    i != k && (rows.get i).testBit j.val && (rows.get j).testBit k.val &&
      ((List.finRange rows.length).all fun a =>
        d.path.testBit a.val == (a == i || a == j || a == k)) &&
      cutOK i j k u v false d.low && cutOK i j k u v true d.high
  else false

def quietMask (rows : List Nat) (m : Nat) : Bool :=
  (List.finRange rows.length).all fun i =>
    m.testBit i.val || (decide (bits rows.length (rows.get i) ≤ 3) &&
      ((rows.get i) % 2^rows.length &&& m) == (rows.get i) % 2^rows.length)

structure WordEntry where
  index : Nat
  cuts : List WordCut

def WordEntry.group (e : WordEntry) : PathRank.Group := book[e.index]?.getD ⟨[],[],[]⟩

def WordEntry.ok (e : WordEntry) : Bool :=
  let g := e.group
  decide (e.index < book.length) && (g.paths == e.cuts.map WordCut.path) &&
    (e.cuts.all fun d => d.valid g.rows) &&
    (List.range (2^g.rows.length)).all fun m => !(quietMask g.rows m) || g.masks.contains m

end Erdos151.Order67.Master
