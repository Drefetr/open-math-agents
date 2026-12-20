import order67_lean.master.SmallScreenDirect
import order67_lean.r13survival.Endpoint

/-! Opposite ends of a spoke with four common neighbours. At a light end,
every exterior admits both a pair of complementary strings and a string
using one colour at most once. Either property at the other end therefore
contradicts the two-colour intersection test. A single edge query suffices
to produce each of the strings for the forbidden positions. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 PathRank

structure SpokeOption where
  pos : Nat
  twin : Bool
  u : Nat
  v : Nat
  first : Nat
  second : Nat
  otherFirst : Nat
  otherSecond : Nat

variable {r : List Nat}

def clearSpokes (i u v : Slot r) (b : Bool) (s : Nat) : Bool :=
  (List.finRange r.length).all fun j => (List.finRange r.length).all fun k =>
    j == i || k == i || !(r.get j).testBit k.val || s.testBit j.val != s.testBit k.val ||
      (s.testBit j.val != b && sameEdge j k u v)

def uniqueSpoke (i : Slot r) (s : Nat) (b : Bool) : Bool :=
  (List.finRange r.length).all fun j => (List.finRange r.length).all fun k =>
    !(r.get i).testBit j.val || !(r.get i).testBit k.val ||
      s.testBit j.val != b || s.testBit k.val != b || j == k

def spokeTest (i u v : Slot r) (twin b : Bool) (s t : Nat) : Bool :=
  clearSpokes i u v b s &&
    (if twin then clearSpokes i u v b t &&
      (List.finRange r.length).all fun j =>
        !(r.get i).testBit j.val || s.testBit j.val != t.testBit j.val
    else uniqueSpoke i s false || uniqueSpoke i s true)

def SpokeOption.valid (d : SpokeOption) (r : List Nat) : Bool :=
  if h : d.pos < r.length ∧ d.u < r.length ∧ d.v < r.length then
    let i : Slot r := ⟨d.pos,h.1⟩
    let u : Slot r := ⟨d.u,h.2.1⟩
    let v : Slot r := ⟨d.v,h.2.2⟩
    spokeTest i u v d.twin false d.first d.second &&
      spokeTest i u v d.twin true d.otherFirst d.otherSecond
  else false

structure SpokeData where
  entry : WordEntry
  blocked : Nat
  plans : List SpokeOption

def SpokeData.flags (d : SpokeData) : Bool :=
  let r := d.entry.group.rows
  d.plans.all (fun p => p.valid r) &&
    (List.finRange r.length).all fun i =>
      let w := d.plans.any fun p => p.pos == i.val && !p.twin
      let t := d.plans.any fun p => p.pos == i.val && p.twin
      (r.length != 8 || bits r.length (r.get i) != 4 || (w && t)) &&
      (!d.blocked.testBit i.val || (bits r.length (r.get i) == 4 && (w || t)))

def independentMask (r : List Nat) (blocked m : Nat) : Bool :=
  (List.finRange r.length).all fun i => m.testBit i.val ||
    (!blocked.testBit i.val && decide (bits r.length (r.get i) ≤ 4) &&
      ((r.get i) % 2^r.length &&& m) == (r.get i) % 2^r.length)

def SpokeData.complete (d : SpokeData) : Bool :=
  let g := d.entry.group
  (List.range (2^g.rows.length)).all fun m =>
    !(independentMask g.rows d.blocked m) || g.masks.contains m

end Erdos151.Order67.Master
