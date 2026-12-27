import PairedBridge
import GroupPrice21

/-! Pair the two terminal degrees at the same surviving vertex. The
    inactive sum uses a separate, one-sided bound on each of the two sides. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 178)} {T : Finset (Fin 178)} {z : Fin 178}
  {D : Fin 178 → Finset (Fin 178)} {k : ℕ} {p a U m : ℤ}
  {d : Direction} {l : Bounds}

theorem terminal (s : Series 21 20 16 G T z D univ k p)
    (L : Ledger 21 20 16 G (T.erase z) k p a U) (cap : graphCap G 21) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (fit : Fits d (supportSize G) k m l) :
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) ≤
      2*((178-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ liveSet G univ, d.cost (cutRow G y)) +
      (d.penalty:ℤ)*(Trial.record G T z D
        (fun i => graphDegree (side (untrimmed good) i))).seven.bare := by
  have hk : k+1 ≤ supportSize G := by
    have sub := card_le_card L.pool.active
    rw [root_live,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin] at sub
    change 178 - (T.erase z).card ≤ supportSize G at sub
    have := (accounting L.walk).1
    omega
  rw [root_live]
  exact PriceCheck.Paired.terminal (child 178) s L cap good ((fits178_iff hk).mp fit)

#print axioms terminal
end
end Erdos151.Cap21.Paired
