import order67_lean.master.OrbitStar

/-! An answer at a light neighbour changes only the edges incident
to that neighbour. The game never overwrites a previous answer. -/
namespace Erdos151.Order67.Master.StarGame
open Reduction Exterior41 PathRank

inductive Play (r : List Nat)
  | win (s : Nat)
  | read (i j : Slot r) (low high : Play r)
  | one (j k : Slot r) (b : Bool) (next : Play r)
  | same (j k l : Slot r) (low high : Play r)
  | either (j k : Slot r) (b : Bool) (l : Slot r) (d : Bool) (left right : Play r)

variable {r : List Nat}

def ready (h : List Nat) (m : Marks r) (i j k : Slot r) : Bool :=
  h.contains j.val && (r.get j).testBit i.val && (r.get j).testBit k.val &&
    i != k && m.all (fun p => j != p.1 && j != p.2.1)

def request (h : List Nat) (m : Marks r) (i j k l : Slot r) (same : Bool) : Bool :=
  ready h m i j k && (r.get j).testBit l.val && i != l && k != l &&
    (bits r.length (r.get j) == 4) == same

def check (h : List Nat) (i : Slot r) (m : Marks r) : Play r → Bool
  | .win s => clear i i m s && (uniqueSpoke i s false || uniqueSpoke i s true)
  | .read u v a b => check h i ((u,v,false)::m) a && check h i ((u,v,true)::m) b
  | .one j k b t => ready h m i j k && bits r.length (r.get j) == 4 &&
      check h i ((j,k,b)::m) t
  | .same j k l a b => request h m i j k l true &&
      check h i ((j,k,false)::(j,l,false)::m) a &&
      check h i ((j,k,true)::(j,l,true)::m) b
  | .either j k b l d a e => request h m i j k l false &&
      check h i ((j,k,b)::m) a && check h i ((j,l,d)::m) e

structure Round where
  rows : List Nat
  clause : List Nat
  i : Slot rows
  game : Play rows

def Round.ok (s : Round) : Bool :=
  s.clause.contains s.i.val && bits s.rows.length (s.rows.get s.i) == 4 &&
  check s.clause s.i [] s.game

end Erdos151.Order67.Master.StarGame
