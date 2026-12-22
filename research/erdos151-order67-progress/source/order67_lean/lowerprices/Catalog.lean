import order67_lean.lowerprices.Types

/-! The live profile loop of Order67Lower.py. Parameters are ambient degree d,
bare degree b, number t of high bare neighbours, and chosen link size k. -/
namespace Erdos151.Order67.LowerPrices

private def contactCap : Nat → Nat
  | 0 => 0
  | j + 1 =>
    let z := contactCap j + (j+1) + 1
    z - ((j+1)*z) % 2

def contacts (d b : Nat) : Nat :=
  let budget := ((List.range (14-d)).map fun i =>
    let j := i+1
    2 * (15 + (if 1 < j then 1 else 0)) * (14-d-j) + 2*b*j +
      (d-b) * contactCap j).foldl max 0
  4 * (66-d) - budget

def rawFloor (d b t : Nat) : Nat :=
  if d = 13 ∧ 9 ≤ b then 192
  else if d ≠ b then contacts d b
  else match b with
    | 10 => if t ≤ 4 then 124 else 122
    | 11 => 146
    | 12 => 164
    | _ => contacts d b

def clipFloor (H d b t : Nat) : Nat :=
  if d ≠ b then contacts d b
  else match b with
    | 10 => if t ≤ 6 ∨ 19+t ≤ H then 124 else 122
    | 11 => if t ≤ 6 then 148 else 146
    | 12 => 166
    | _ => contacts d b

def linkDelta (h k : Nat) : Nat := if h = 0 then 0 else (h-2)/k + 1

def basicFloor (h k : Nat) : Nat :=
  let delta := linkDelta h k
  max (max ((h*delta+1)/2) (k*delta)) (min ((3*h+1)/2) (h-1+(h-2-k)^2))

def linkFloor (h k : Nat) : Nat :=
  let m := basicFloor h k
  if k+3 ≤ h then
    let moment := (h*(h-1+3*k)+2*(k+3)-1)/(2*(k+3))
    max m (min (max (max ((3*h+1)/2) (3*k)) moment) (2*h-5+(h-3-k)^2))
  else m

def tail (h k i : Nat) : Nat :=
  let lo := h-1-k
  let hi := h-1-linkDelta h k
  let tot := h*(h-1)-2*linkFloor h k
  if i ≤ lo then tot-h*i
  else if hi ≤ i then 0
  else (tot-lo*h)*(hi-i)/(hi-lo)

def linkOK (h k : Nat) : Bool :=
  if h = 0 then k == 0
  else decide (0 < k ∧ k < h ∧ linkDelta h k ≤ k ∧ 2 * basicFloor h k ≤ h*k)

def legal (p : Key) (d k : Nat) : Bool :=
  let h := d-p.b
  decide (p.b ≤ d ∧ p.t ≤ p.b) && (p.pure == (d == p.b)) && linkOK h k &&
    decide ((p.b+k < 11 ∨ p.b-p.t ≤ 6) ∧ (p.b+k < 12 ∨ p.b-p.t ≤ 5) ∧
      contacts d p.b ≤ 2*(4*(p.b-p.t)+12*p.t+11*h)) &&
    (!p.a || decide (8 ≤ h ∧ k+4 ≤ h ∧ (p.b ≠ 5 ∨ 3 ≤ p.t)))

/-- Every legal degree and link size for p. k=0 covers the empty link. -/
def variants (p : Key) : List (Nat × Nat) :=
  (List.range 14).flatMap fun d =>
    ((List.range (d-p.b+1)).filter (legal p d)).map fun k => (d,k)

/-- Prefix of impossible high-contact counts discarded by the raw and anchor tests. -/
def eligible (p : Key) : Bool :=
  if p.a then !p.pure && decide (p.b ≤ 5 ∧ (p.b ≠ 5 ∨ 3 ≤ p.t))
  else if p.pure then
    decide (p.b-p.t ≤ 7 ∧ (p.b < 11 ∨ p.b-p.t ≤ 6) ∧ (p.b < 12 ∨ p.b-p.t ≤ 5))
  else
    decide (p.b ≤ 11 ∧ p.b-p.t ≤ 7 ∧ (p.b < 10 ∨ p.b-p.t ≤ 6) ∧
      (p.b < 11 ∨ p.b-p.t ≤ 5))

def groups : List Key :=
  (List.range 14).flatMap fun b =>
    (List.range (b+1)).flatMap fun t =>
      [⟨b,t,false,false⟩,⟨b,t,false,true⟩,⟨b,t,true,false⟩].filter eligible

end Erdos151.Order67.LowerPrices
