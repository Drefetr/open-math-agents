import Init

/-!
Local integer prices for the active cut. A row records the ambient
marked and bare degrees, the two degrees into the active set, and
membership in that set. All tests range over the 3,060 admissible
patterns, including marked degrees two through four.
-/

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand

/-- Closed form of the sharp repair allowance on the degree triangle.
The equality to the original maximum is checked in GeneralCap14Repair. -/
def repairBill (d b : Nat) : Nat :=
  if d = 14 then 28 else
    max (448 - 30*d + (d-b-6))
      (if d = 10 then 154-3*b else if d = 11 then 132-4*b else if d = 12 then 96-2*b else 0)

/-- Ambient marked and bare degrees and their parts into the active set. -/
structure CutRow where
  m : Nat
  b : Nat
  a : Nat
  q : Nat
  live : Bool

namespace CutRow

variable (x : CutRow)

def d := x.m + x.b
def h := x.b - x.a
def r := x.m - x.q
def bill := repairBill x.d x.b
def lost := if x.m = 0 then 16*x.a - x.bill else 0
def bareFlow : Int := if x.live then x.h else -(x.a : Int)
def markFlow : Int := if x.live then x.r else -(x.q : Int)
def count : Int := if x.live then 1 else 0
def internal : Int := if x.live then x.a else 0
def bareInc : Int := if x.live then x.b else 0
def excess : Int := if x.live then (x.q : Int)-8 else 0
def debt : Int := if x.live then 6-(x.b : Int) else 0
def high : Int := if x.live then 0 else max 0 ((x.d : Int)-10)
def width : Int := (x.d : Int)+x.b

/-- Active roots, all destinations. The rank term is charged against
triangles lying wholly in the active set. -/
def activeRaw : Nat := 2*(x.a+x.q)*x.b + x.q*x.m
def activeCost (n : Nat) : Int :=
  if x.live then 4*((n : Int)-1-x.d)-x.bill else 0
def activeReserve (n : Nat) : Int :=
  (x.activeRaw : Int) - x.lost -
    (if x.live then (2*x.b+x.m : Nat) else x.q) - 24*x.count - x.activeCost n

/-- Inactive roots, active destinations. The correction for unused bare
columns is collected at the middle vertex of a path. -/
def inactiveRaw : Nat := 2*(x.h+x.r)*x.a + x.r*x.q
def unused : Nat := if x.a = 0 then x.h else 0
def inactiveCost (s : Nat) : Int :=
  if x.live then 0 else x.q + max (4*((s : Int)-x.a-x.q)-x.bill) (-2*(x.b : Int))
def inactiveReserve (s : Nat) : Int :=
  (x.inactiveRaw : Int) - 2*x.unused - x.inactiveCost s

def hitCost (s : Nat) : Int :=
  let targets := (s : Int) - x.a - x.q
  let missed : Int := if x.d = 14 then 0 else if x.d = 13 then 3 else if x.d = 12 then 9 else 19
  if x.live then 0 else x.q + max (4*targets-x.bill)
    (if x.d < 11 then 0 else 2*max 0 (targets-missed))

def hitReserve (s : Nat) : Int := (x.inactiveRaw : Int) - x.hitCost s

end CutRow

def everyRow (ok : CutRow → Bool) : Bool :=
  (List.range 15).all fun m =>
    m == 1 || (List.range (15-m)).all fun b =>
      (List.range (b+1)).all fun a =>
        (List.range (m+1)).all fun q =>
          ok ⟨m,b,a,q,false⟩ && (q < 8 || ok ⟨m,b,a,q,true⟩)

def CutRow.incidenceTest (x : CutRow) : Bool :=
  let K := x.activeReserve 85 + 28*x.bareFlow + 16*x.internal
  decide (6*(K + 25*x.markFlow) + 37*x.excess + 162*x.count ≤ 59*x.bareInc ∧
    (x.m = 0 ∨ 5 ≤ x.m → K + 22*x.markFlow + 4*x.excess + 40*x.count ≤ 12*x.bareInc))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem incidenceTest_checked : everyRow CutRow.incidenceTest = true := by decide +kernel


structure CutPrice where
  lo : Nat
  width : Int
  debt : Int
  high : Int
  roots : Int
  reverse : Int
  energy : Int
  first : Int
  bare : Int
  mark : Int
  ac : Int
  ic : Int

def CutPrice.test (p : CutPrice) (x : CutRow) : Bool :=
  decide (p.width*x.width + p.debt*x.debt + p.high*x.high +
    p.roots*x.activeReserve 85 + p.reverse*x.inactiveReserve p.lo +
    p.energy*x.excess + p.first*x.hitReserve p.lo +
     p.bare*x.bareFlow + p.mark*x.markFlow ≤
    p.ic + (p.ac-p.ic)*x.count)

def CutPrice.valid (p : CutPrice) : Bool :=
  decide (0 < p.lo ∧ 0 ≤ p.roots ∧ 0 ≤ p.reverse ∧ 0 ≤ p.first) && everyRow p.test

def scalar33 : CutPrice := ⟨33,0,162,252,10,12,83,0,387,174,825,356⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem scalar33_checked : scalar33.valid = true := by decide +kernel

def scalar34 : CutPrice := ⟨34,0,144,224,9,11,74,0,344,155,732,288⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem scalar34_checked : scalar34.valid = true := by decide +kernel

def scalar36 : CutPrice := ⟨36,0,126,196,13,10,81,0,384,244,416,393⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem scalar36_checked : scalar36.valid = true := by decide +kernel

def energyPrice : CutPrice := ⟨21,0,0,0,9,0,106,0,214,277,60,60⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem energyPrice_checked : energyPrice.valid = true := by decide +kernel

def orderPrice : CutPrice := ⟨21,0,0,0,1,0,13,0,25,32,14,3⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem orderPrice_checked : orderPrice.valid = true := by decide +kernel

def width21 : CutPrice := ⟨21,31,62,0,0,1,57,3,90,-21,1148,688⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem width21_checked : width21.valid = true := by decide +kernel

def width22 : CutPrice := ⟨22,7,14,0,0,0,15,1,22,-4,272,148⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem width22_checked : width22.valid = true := by decide +kernel

def width23 : CutPrice := ⟨23,8,16,0,0,0,14,1,22,-5,292,172⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem width23_checked : width23.valid = true := by decide +kernel

def width24 : CutPrice := ⟨24,16,32,0,1,0,40,2,67,8,587,346⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem width24_checked : width24.valid = true := by decide +kernel

def width25 : CutPrice := ⟨25,15,30,0,1,0,38,2,65,13,554,320⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem width25_checked : width25.valid = true := by decide +kernel

def width26 : CutPrice := ⟨26,24,48,0,3,2,60,0,119,48,767,554⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem width26_checked : width26.valid = true := by decide +kernel

def width28 : CutPrice := ⟨28,49,98,0,2,3,14,0,88,-2,1206,1224⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem width28_checked : width28.valid = true := by decide +kernel

end Erdos151.GeneralLower.PaidDeletion.DirectBand
