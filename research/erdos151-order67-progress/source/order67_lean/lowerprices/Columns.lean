import order67_lean.lowerprices.Interface
import order67_lean.lowerprices.Catalog

/-! Equality rates are signed. Every lower-bound rate is a natural. -/
namespace Erdos151.Order67.LowerPrices

structure PrivateRate where
  den : Nat
  num : Nat
  z : Int
  price : Nat

structure Rates where
  low : Int
  high : Int
  mark : Int
  raw : Nat
  clip : Nat
  back : Nat
  unit : Nat
  inside : Nat
  need : Nat
  tails : List (Nat × Nat)
  priv : List PrivateRate

structure Defects where
  vertex : Nat
  bare : Nat
  mark : Nat
  unit : Nat
  slack : Nat
  repair : Nat
  receive : Nat
  cut : Nat

def Defects.correction (f : Defects) : Int :=
  67 * (f.vertex : Int) + 435 * f.bare + 435 * f.mark + 10452 * f.unit +
    35912 * f.slack + 67 * f.repair + 175071 * f.receive + f.cut

structure Book where
  H : Nat
  slice : Bool
  weighted : Bool
  high : Int
  low : Int
  live : Int
  e : Int
  debt : Int
  one : Int
  exchange : Nat
  flow : Nat
  f : Defects
  rates : Key → Rates

def Book.target (c : Book) : Int := if c.slice then 39 * 1336 else 103
def Book.rhs (c : Book) : Int :=
  c.high * c.H + c.low * (67 - (c.H : Int)) + c.one
def Book.gap (c : Book) : Int := -scale * c.target - c.rhs
def Book.upper (c : Book) : Int := c.gap + c.f.correction

noncomputable section
def ts (r : Rates) (f : Nat → Int) : Int :=
  (r.tails.map fun i => (i.2 : Int) * f i.1).sum
def ps (r : Rates) (f : PrivateRate → Int) : Int :=
  (r.priv.map fun i => (i.price : Int) * f i).sum

def rawB (q : Key) := 2 * ((q.b : Int) - 1)
def clipB (p q : Key) := 2 * ((q.b : Int) - q.t - (if p.high then 0 else 1))
def backB (q : Key) : Int := (if q.pure then (q.b : Int) else 13) - q.t
def privateB (p q : Key) (i : PrivateRate) : Int :=
  2 * (i.den : Int) * ((q.b : Int) - q.t) -
    (i.num : Int) * max 0 (14 - (p.b : Int) - q.b + q.t)
def rawM (q : Key) := 2 * (q.b : Int)
def clipM (q : Key) := 2 * ((q.b : Int) - q.t) - (if q.high then 4 else 0)
def backM (q : Key) : Int := if q.high then 4 else 0
def baseClip (H : Nat) (p : Key) (d : Nat) : Int :=
  4 * ((H : Int) - p.t - (if p.high then 1 else 0)) - clipFloor H d p.b p.t

def bareEnd (c : Book) (p q : Key) : Int :=
  let r := c.rates p
  (if q.high then r.high else r.low) +
    (r.raw : Int) * rawB q + (r.clip : Int) * clipB p q +
    (if p.high then (r.back : Int) * (2 * backB q) else 0) +
    ps r (privateB p q)

def markEnd (c : Book) (p q : Key) : Int :=
  let r := c.rates p
  r.mark + (r.raw : Int) * rawM q + (r.clip : Int) * clipM q -
    (if p.high then (r.back : Int) * backM q else 0) -
    (if p.a && !q.a then (r.inside : Int) + c.e else 0) +
    (if q.high then ts r (fun i => i) else 0)

/-- Ordered units, recipient first. -/
def unitBill (c : Book) (p q : Key) : Int :=
  let r := c.rates p
  let s := c.rates q
  ((r.raw : Int) + r.clip) - ((s.unit : Int) + if p.high then ts s (fun _ => 1) else 0)

def points (c : Book) (p : Key) (d k : Nat) : Int :=
  if c.slice then 13 * width d p.b k - (if c.weighted then 3 * theta p.b else 0)
  else if p.a then ((d-p.b : Nat) : Int) - 8 else 0

def privateV (H : Nat) (p : Key) (i : PrivateRate) : Int :=
  (i.den : Int) * 4 * ((H : Int) - p.t - 1) - i.z
def baseBack (H : Nat) (p : Key) (d : Nat) : Int :=
  4 * (67 - (H : Int) - d + p.t)
def demand (p : Key) (d : Nat) : Int := if !p.high && d == 13 then 1 else 0
def capacity (h k : Nat) : Int := (h * (h-1) - 2 * linkFloor h k : Nat)

def base (c : Book) (p : Key) (d k : Nat) : Int :=
  scale * points c p d k + (if p.high then c.high else c.low) +
    (if p.a then c.live + c.e * (((d-p.b : Nat) : Int)-8) + c.debt * (5-(p.b : Int)) else 0)

def vertexBill (c : Book) (p : Key) (d k : Nat) : Int :=
  let r := c.rates p
  let h := d-p.b
  base c p d k -
    (r.low * ((p.b : Int)-p.t) + r.high * p.t) - r.mark * h -
    (r.raw : Int) * rawFloor d p.b p.t + (r.clip : Int) * baseClip c.H p d +
    (r.unit : Int) * capacity h k + ts r (fun i => tail h k i) +
    (if p.a then (r.inside : Int) * ((h : Int)-8) else 0) -
    (if p.high then (r.back : Int) * baseBack c.H p d else 0) +
    ps r (privateV c.H p) - (r.need : Int) * demand p d

def slackBill (c : Book) (p : Key) : Int :=
  if p.high then ((c.rates p).back : Int) - c.exchange
  else (c.exchange : Int) - (c.rates p).clip

def bothBill (r : Rates) : Int := (r.need : Int) - r.raw - r.clip
def rawBill (r : Rates) : Int := (r.need : Int) - 6 * r.raw
def poolBill (c : Book) (r : Rates) : Int := (r.need : Int) - 6 * c.flow
def receiveBill (c : Book) (r : Rates) : Int := bothBill r + c.flow

def localTest (c : Book) (p : Key) : Bool :=
  let r := c.rates p
  (variants p).all (fun dk => decide (vertexBill c p dk.1 dk.2 ≤ c.f.vertex)) &&
    decide (slackBill c p ≤ c.f.slack) &&
    (p.high || p.pure || decide (bothBill r ≤ c.f.repair ∧ rawBill r ≤ c.f.repair ∧
      poolBill c r ≤ c.f.repair)) &&
    (decide (8 < p.b) || decide (receiveBill c r ≤ c.f.receive))

def pairTest (c : Book) (p q : Key) : Bool :=
  (!compatible p q || decide (bareEnd c p q + bareEnd c q p ≤ c.f.bare)) &&
    (p.pure || q.pure || decide (markEnd c p q + markEnd c q p ≤ c.f.mark ∧
      unitBill c p q ≤ c.f.unit ∧ unitBill c q p ≤ c.f.unit))

structure Checked (c : Book) : Prop where
  single : ∀ p ∈ groups, localTest c p = true
  pair : ∀ p ∈ groups, ∀ q ∈ groups, pairTest c p q = true

def Key.code (p : Key) : Nat := ((14*p.b+p.t)*2+p.a.toNat)*2+p.pure.toNat

def test (c : Book) (p : Key) : Bool :=
  localTest c p && groups.all (fun q => pairTest c p q)

theorem checked {c : Book} (h : groups.all (test c) = true) : Checked c := by
  simp only [test, List.all_eq_true, Bool.and_eq_true] at h
  exact ⟨fun p a => (h p a).1, fun p a => (h p a).2⟩

end
end Erdos151.Order67.LowerPrices
