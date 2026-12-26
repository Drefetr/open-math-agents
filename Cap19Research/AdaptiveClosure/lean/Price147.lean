import PriceChecker
import Gate147

namespace Erdos151.PriceCheck
open Erdos151.Cap19
open Erdos151.GeneralLower.PaidDeletion.DirectBand

def model147 : Model where
  C := 19
  n := 147
  q := 20
  beta := 16
  host := Bid.host
  child := fun m => (flo18 m : ℤ)

/- Force the entire model to agree with the original bid predicate.
   This conversion is intentional. It must fail on any formula drift. -/
theorem specialize147 {b : Bid} {s k : ℕ} {m : ℤ} {l : Bounds}
    (h : model147.Fits b s k m l) : b.fits s k m l := by
  exact h

theorem toCovered147 (h : model147.Covered) : Erdos151.Cap19.Covered := by
  intro s k hs hn m lo hi
  obtain ⟨b,l,hb⟩ := h s k hs hn m lo hi
  exact ⟨b,l,specialize147 hb⟩

/- A support proof may use its own selector. Existential elimination stays
   inside Prop. This avoids reducing one giant index of all supports. -/
def SupportOK (p : Model) (s : ℕ) : Prop := ∃ pool : Pool p, checkSupport p pool s = true

theorem assemble {p : Model} (h : ∀ s, p.q ≤ s → s ≤ p.n → SupportOK p s) : p.Covered := by
  intro s k hsk hs m lo hi
  obtain ⟨pool,hp⟩ := h s (by omega) hs
  unfold checkSupport at hp
  have row := List.all_eq_true.mp hp k (in_interval (Nat.zero_le k) (by omega))
  unfold peakRow at row
  have cell := List.all_eq_true.mp row m (in_signed lo hi)
  obtain ⟨t,_,win⟩ := List.any_eq_true.mp cell
  exact ⟨t.bid, wins_sound t win⟩

#print axioms specialize147
#print axioms toCovered147
#print axioms assemble
end Erdos151.PriceCheck
