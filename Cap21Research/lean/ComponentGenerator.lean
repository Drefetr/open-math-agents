import HostGenerator
import ComponentPrices

/-! Scalar generator over all hosts, pair sums, live labels and
    deletion states, including interior bare-degree choices. -/
namespace Erdos151.PriceCheck.Paired.Live.Components
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Bid)

structure Direction where
  b : Bid
  crossing : ℕ
  rates : Prices

def Direction.base (a : Direction) : Offer := ⟨a.b,a.crossing,0,fun _ => 0⟩

def Direction.scalar (a : Direction) (p : Model) (m : ℤ) : HostScalar.Direction :=
  ⟨a.b,a.crossing,a.rates.rule p m,share a.rates.charges⟩

def degreePrice (p : Model) (a : Direction) (k t : ℕ) :=
  HostScalar.degreePrice p (a.scalar p 0) k t

def cost (p : Model) (a : Direction) (k : ℕ) (m : ℤ) :=
  HostScalar.cost p (a.scalar p m) k m

def offer (p : Model) (a : Direction) (k : ℕ) (m : ℤ) :=
  HostScalar.offer p (a.scalar p m) k m

def chosen (p : Model) (a : Direction) (m : ℤ) :=
  HostScalar.chosen p (a.scalar p m) m

def price (p : Model) (a : Direction) (s k : ℕ) (m : ℤ) :=
  HostScalar.price p (a.scalar p m) s k m

def accepts (p : Model) (a : Direction) (s k : ℕ) (m : ℤ) :=
  HostScalar.accepts p (a.scalar p m) s k m

variable {p : Model} {a : Direction} {s k : ℕ} {m : ℤ}

theorem cost_bound (a : Direction) (x : CutRow) {i j : ℕ} (hi : i ≤ p.C) (hj : j ≤ p.C)
    (w : (i:ℤ)+j ≤ x.width) {u : Label} (valid : Valid (m+2*p.width) x ((i:ℤ)+j) u) :
    p.line a.b k true i + p.line a.b k true j + a.rates.reward p m a.base x ((i:ℤ)+j) u ≤
    cost p a k m x :=
  HostScalar.cost_bound (a.scalar p m) x hi hj w valid

theorem sound (ok : accepts p a s k m) :
    Fits p (offer p a k m) a.rates s k m (price p a s k m) := by
  obtain ⟨fit,budget⟩ := HostScalar.sound (p:=p) (a:=a.scalar p m) (s:=s) (k:=k) (m:=m) rfl ok
  exact ⟨fit,budget⟩

#print axioms sound
end Erdos151.PriceCheck.Paired.Live.Components
