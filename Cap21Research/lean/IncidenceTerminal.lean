import LinkTerminal
import IncidencePrices
import SharpIncidence

namespace Erdos151.PriceCheck.Paired.Live
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive Erdos151.Adaptive.Intrinsic
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {M : Model} {G : SimpleGraph (Fin M.n)} {T : Finset (Fin M.n)} {z : Fin M.n}
  {D : Fin M.n → Finset (Fin M.n)} {k : ℕ} {p a U m : ℤ}
  {d : Offer} {l : Bounds}

namespace Incidence
variable {w : Prices}

theorem incidence_record (sharp : Bool) {n C : ℕ} {H : SimpleGraph (Fin n)} {P : Finset (Fin n)} {x : Fin n}
    (h4 : H.CliqueFree 4) (hz : PaidDeletion.Live H P x) (peak : LowPeak C H P m) :
    (cut sharp).target ≤ (∑ y ∈ P.erase x ∩ activeSet H, (cut sharp).row (label H P x y)) +
      (cut sharp).last (extraAt H P x) := by
  rw [(cut sharp).record hz]
  cases sharp
  · have := incidence_cut h4 hz peak
    simp [cut]
    omega
  · have := sharp_incidence_cut h4 hz peak
    simp [cut]
    omega

theorem strong_record (w : Prices) (d : Offer)
    (s : Series M.C M.q M.beta G T z D univ k p) (h4 : G.CliqueFree 4) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (peak : LowPeak M.C G T m) :
    w.strong.paid M d G T z D (fun i => graphDegree (side (untrimmed good) i)) :=
    (cut w.sharp).extend_paid w.rate (M:=M) (r:=w.base.strong) s
      (Link.strong_record (M:=M) w.base d s h4 good peak)
      (incidence_record w.sharp h4 s.last.2.1 peak)

set_option maxHeartbeats 1600000 in
theorem terminal (floor : ChildFloor M) (s : Series M.C M.q M.beta G T z D univ k p)
    (L : Ledger M.C M.q M.beta G (T.erase z) k p a U)
    (h4 : G.CliqueFree 4) (cap : graphCap G M.C) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (low : ∀ y ∈ liveSet G T, -m ≤ adaptiveScore M.C G T y)
    (fit : Fits M d w (supportSize G) k m l) :
    let r := w.rule M m
    let t := Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i));
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) +
        r.bonus M ≤
      2*((M.n-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ activeSet G, d.cost (cutRow G y)) +
      r.final (t.e z) + (d.crossing:ℤ)*t.seven.crossing + (d.b.paid:ℤ)*t.seven.slack2 := by
  apply terminalRule floor s L h4 cap good low fit
  rw [Prices.rule]
  split
  · rename_i small
    exact strong_record (M:=M) w d s h4 good (m:=m) ⟨small,low⟩
  · exact paid_record (M:=M) w.base.base.base.base d s h4 good

#print axioms incidence_record
#print axioms strong_record
#print axioms terminal
end Incidence
end
end Erdos151.PriceCheck.Paired.Live
