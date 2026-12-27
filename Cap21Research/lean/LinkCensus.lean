/-! Independent finite replay of labelled links. Position 0 is an eight,
    1 through 4 are independent tens next to 0, and 5 through 7 are nines.
    The proof of link_exclusion is independent of this computation. -/
namespace Erdos151.Adaptive.Intrinsic.Census

/-- A nine's neighbours among positions 0 through 4. A nine touching
    position 0 cannot touch any ten without creating a triangle. -/
def masks := (List.range 32).filter fun m => m == 1 || m % 2 == 0

def bit (x i : Nat) := (x >>> i) &&& 1

/-- Minimum number of monochromatic edges at a ten.
    Position 0 is fixed at colour zero. The four tens can be coloured
    independently because they have no edges between them. -/
def best (x y z i p : Nat) :=
  let a := bit x i
  let b := bit y i
  let c := bit z i
  let s := a*bit p 0 + b*bit p 1 + c*bit p 2
  min s (1+a+b+c-s)

/-- x,y,z encode the three nines. The three bits in e are the edges
    xy, xz and yz, respectively. -/
def firm (x y z e : Nat) := (List.range 8).all fun p =>
  let i := bit p 0
  let j := bit p 1
  let k := bit p 2
  let fixed := (1-i)*bit x 0 + (1-j)*bit y 0 + (1-k)*bit z 0 +
    (if i == j then bit e 0 else 0) + (if i == k then bit e 1 else 0) +
    (if j == k then bit e 2 else 0)
  fixed + best x y z 1 p + best x y z 2 p + best x y z 3 p + best x y z 4 p >= 2

/-- A nonempty stable set omits 0. Tens already spend their exit on
    0, and nines have no exit. Test every subset against the seven rows. -/
def survives (x y z e : Nat) : Bool :=
  let t i := 32*bit x i + 64*bit y i + 128*bit z i
  let rows := [t 1,t 2,t 3,t 4,x+64*bit e 0+128*bit e 1,
    y+32*bit e 0+128*bit e 2,z+32*bit e 1+64*bit e 2]
  let stable := (List.range 127).filter fun v =>
    let s := 2*(v+1)
    (List.range 7).all fun i =>
      bit s (i+1) == 0 || (rows[i]! &&& s) == rows[i]!
  (List.range 7).all fun i => stable.any fun v => bit (v+1) i == 0

def pop (x : Nat) := bit x 0 + bit x 1 + bit x 2 + bit x 3 + bit x 4

structure Counts where
  eligible : Nat
  firmLinks : Nat
  surviving : Nat
  deriving DecidableEq

def total (xs : List Counts) : Counts := xs.foldl
  (fun a b => ⟨a.eligible+b.eligible, a.firmLinks+b.firmLinks, a.surviving+b.surviving⟩)
  ⟨0,0,0⟩

def contribution (x y z e : Nat) : Counts :=
  let a := bit e 0
  let b := bit e 1
  let c := bit e 2
  if e == 7 || (a == 1 && (x &&& y) != 0) || (b == 1 && (x &&& z) != 0) ||
      (c == 1 && (y &&& z) != 0) ||
      pop x + a + b < 2 || pop y + a + c < 2 || pop z + b + c < 2 then ⟨0,0,0⟩
  else if firm x y z e then ⟨1,1,if survives x y z e then 1 else 0⟩
  else ⟨1,0,0⟩

/-- Each ten needs at least one of the three nines in addition to
    position 0. Bits 1 through 4 of the union must therefore all be set. -/
def count (x : Nat) := total (masks.map fun y => total (masks.map fun z =>
  if (x ||| y ||| z) < 30 then ⟨0,0,0⟩
  else total ((List.range 8).map (contribution x y z))))

set_option maxHeartbeats 0
set_option maxRecDepth 65536

theorem census : total (masks.map count) = ⟨3622,126,0⟩ := by decide +kernel

#print axioms census
end Erdos151.Adaptive.Intrinsic.Census
