/-! A finite arithmetic check for the two possible deletion paths.
A box covers the quotient of the active marked mass by seven,
the initial excess, and the shortfall in bare degrees.
The lower corner for weight uses the upper corner for shortfall.
All splits are inclusive and are checked by the soundness proof. -/
namespace Erdos151.Order67.G11Core.RemovalScan

def triangle : Nat → Nat
  | 1 => 310
  | 2 => 296
  | 3 => 284
  | 4 => 271
  | 5 => 258
  | 6 => 244
  | 7 => 234
  | _ => 0

def step (k d e i : Nat) : Nat :=
  36 - min 20 (min (4*((d+5*i)/k)) (2*((2*d-e+18*i)/k)))

def paid (k d e : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => paid k d e i + step k d e i

def weight (i k d e : Nat) := 4 * triangle i + paid k d e i

def test (w t e g d : Nat) : Bool :=
  decide (38608 ≤ 30*w+21*t+3*g+20*d) ||
  decide (18896 ≤ 14*w+16*t+16*e+4*g+7*d) ||
  decide (27023 ≤ 18*w+75*t+4*g+17*d)

structure Box where
  x : Nat
  y : Nat
  e : Nat
  f : Nat
  d : Nat
  r : Nat

def first : Box := ⟨1,19,2,57,2,90⟩

def splitBox (a : Box) : Box × Box :=
  let p := (a.x+a.y)/2
  let q := (a.e+a.f)/2
  let r := (a.d+a.r)/2
  if max (a.f-a.e) (a.r-a.d) ≤ 2*(a.y-a.x) then
    (⟨a.x,p,a.e,a.f,a.d,a.r⟩, ⟨p+1,a.y,a.e,a.f,a.d,a.r⟩)
  else if a.r-a.d ≤ a.f-a.e then
    (⟨a.x,a.y,a.e,q,a.d,a.r⟩, ⟨a.x,a.y,q+1,a.f,a.d,a.r⟩)
  else
    (⟨a.x,a.y,a.e,a.f,a.d,r⟩, ⟨a.x,a.y,a.e,a.f,r+1,a.r⟩)

def minimumT (i j : Nat) := max (22+9*(i-1)) (22+19*(j-1))
def size (i j : Nat) := 20 + max (i-1) (3*(j-1))
def mass (a : Box) := max 9 (7*a.x)
def low (i j : Nat) (a : Box) :=
  max a.e (max ((mass a+8)/9) (minimumT i j-47))
def high (i j : Nat) (a : Box) :=
  min a.f (min a.r (77 - size i j))
def energy (i j : Nat) (a : Box) :=
  max (max (size i j + low i j a) (minimumT i j))
    (max ((98+76*(i-1)+3-5*high i j a)/4)
      ((108+87*(j-1)+low i j a+4)/5))

def passes (i j : Nat) (a : Box) : Bool :=
  let u := low i j a
  let t := energy i j a
  decide (high i j a < u) || decide (77 < t) ||
  test (max (weight i 20 a.r u) (weight j (20-a.y) a.r u))
    t u (mass a) (max a.d u)

def check (i j : Nat) : Nat → Box → Bool
  | 0, _ => false
  | n+1, a =>
    if passes i j a then true
    else check i j n (splitBox a).1 && check i j n (splitBox a).2

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
theorem verified :
    (List.range 7).all (fun i =>
      (List.range 3).all fun j => check (i+1) (j+1) 21 first) = true := by
  decide +kernel

end Erdos151.Order67.G11Core.RemovalScan
