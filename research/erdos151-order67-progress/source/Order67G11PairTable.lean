import Order67G11PairPrices
import Order67G11TriangleTwelveData

/-! The predecessor rows at both deletions are the proved triangle-free
edge floors. Keys in the public table do not contain the coefficients. -/
namespace Erdos151.Order67.G11.Pair
open TriangleTwelve

inductive Shape
  | count
  | odd
  | square
  | triangle
  deriving DecidableEq, Repr

def Shape.weight : Shape → Nat → Nat
  | .count, _ => 1
  | .odd, d => 2*d-19
  | .square, d => min ((d-9)^2) 14
  | .triangle, d => (d-9) + (d-10) + (d-11)

structure Entry where
  cap : Nat
  order : Nat
  edges : Nat
  shape : Shape
  bound : Nat
  deriving DecidableEq, Repr

def Entry.test (x : Entry) (b : Book) : Bool :=
  let p : Problem := ⟨x.cap,x.order,x.edges,twelveRow (x.cap-1),twelveRow (x.cap-2)⟩
  p.verify b x.shape.weight x.bound

def priced (x : Entry) := ∃ b, x.test b = true

def certifies : List Entry → List Book → Bool
  | [], [] => true
  | e :: es, b :: bs => e.test b && certifies es bs
  | _, _ => false

theorem certifies_sound {es : List Entry} {bs : List Book}
    (h : certifies es bs = true) : ∀ e ∈ es, priced e := by
  induction es generalizing bs with
  | nil => intro e he; cases he
  | cons v vs ih =>
    cases bs with
    | nil => contradiction
    | cons w ws =>
      rw [certifies,Bool.and_eq_true] at h
      intro e he
      cases List.mem_cons.mp he with
      | inl same => exact same.symm ▸ (show priced v from ⟨w,h.1⟩)
      | inr sub => exact ih h.2 _ sub

def book (scale : Nat) (base slope : Int) (rates : List Rate) : Book :=
  ⟨scale,base,slope,fun i => (rates[i]?).getD default⟩

end Erdos151.Order67.G11.Pair
