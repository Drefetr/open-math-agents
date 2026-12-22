import Order67G11PoolData

/-! Finite proof for the dynamic deletion prices. A box bounds the
number of dense vertices, the excess and the bare shortfall. The total
energy and live count are bounded using both path lengths. The second
path has length zero exactly in the branch allowing only the first path. -/
namespace Erdos151.Order67.G11Core.PoolScan

def triangle : Nat → Nat
  | 1 => 312
  | 2 => 299
  | 3 => 285
  | 4 => 272
  | 5 => 258
  | 6 => 244
  | 7 => 234
  | _ => 0

def paid (j r T t u e f d : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => paid j r T t u e f d i +
    poolPrice (poolCount (currentRule r T 20 j i) (currentSize r t 20 j i) u f) d e i

def weight (j r T t u e f d : Nat) : Nat :=
  4 * triangle j + paid j r T t u e f d j

def test (w T e u d : Nat) : Bool :=
  decide (23479 ≤ 18*w+15*T+20*u+10*d) ||
  decide (10545 ≤ 8*w+4*T+10*e+12*u+3*d) ||
  decide (13639 ≤ 10*w+18*T+e+16*u+6*d) ||
  decide (14902 ≤ 10*w+12*T+16*e+85*u+11*d)

structure Box where
  x : Nat
  y : Nat
  e : Nat
  f : Nat
  d : Nat
  r : Nat

def first (j : Nat) : Box :=
  if j = 0 then ⟨18,46,2,57,2,230⟩ else ⟨1,17,2,57,2,230⟩

def splitBox (a : Box) : Box × Box :=
  let p := (a.x+a.y)/2
  let q := (a.e+a.f)/2
  let r := (a.d+a.r)/2
  if max (a.f-a.e) (a.r-a.d) ≤ 4*(a.y-a.x) then
    (⟨a.x,p,a.e,a.f,a.d,a.r⟩, ⟨p+1,a.y,a.e,a.f,a.d,a.r⟩)
  else if a.r-a.d ≤ a.f-a.e then
    (⟨a.x,a.y,a.e,q,a.d,a.r⟩, ⟨a.x,a.y,q+1,a.f,a.d,a.r⟩)
  else
    (⟨a.x,a.y,a.e,a.f,a.d,r⟩, ⟨a.x,a.y,a.e,a.f,r+1,a.r⟩)

def capT (j : Nat) (short : Bool) := if short then 30+19*(j-1) else 77
def minT (i j : Nat) (short : Bool) :=
  max (max (22+9*(i-1)) (22+19*(j-1))) (if short || j = 0 then 0 else 31+19*(j-1))
def size (i j : Nat) := 20 + max (i-1) (3*(j-1))
def low (i j : Nat) (short : Bool) (a : Box) :=
  max (max a.e a.x) (minT i j short - 46)
def high (i j : Nat) (short : Bool) (a : Box) :=
  min (min a.f a.r) (min (capT j short - size i j) (5*a.y))
def energy (i j : Nat) (short : Bool) (a : Box) :=
  let l := low i j short a
  let h := high i j short a
  max (max (minT i j short) (size i j+l))
    (max ((98+76*(i-1)+3-5*h)/4) ((108+87*(j-1)+l+4)/5))

def passes (i j : Nat) (short : Bool) (a : Box) : Bool :=
  let l := low i j short a
  let h := high i j short a
  let T := energy i j short a
  let t := max (size i j) (T-h)
  let F := capT j short
  decide (h < l) || decide (F < T) || decide (46 < t) ||
  test (max (weight i 0 F t a.y l h a.r) (weight j 2 F t a.y l h a.r))
    T l a.x (max a.d l)

def check (i j : Nat) (short : Bool) : Nat → Box → Bool
  | 0, _ => false
  | n+1, a =>
    if passes i j short a then true
    else check i j short n (splitBox a).1 && check i j short n (splitBox a).2

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem verified :
    (List.range 7).all (fun p => (List.range 4).all fun j =>
      check (p+1) j false 22 (first j) &&
        (decide (j = 0) || check (p+1) j true 22 (first j))) = true := by
  decide +kernel

end Erdos151.Order67.G11Core.PoolScan
