import SeriesPrice
import Bid162
import Intrinsic20
namespace Erdos151.Cap20
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {G : SimpleGraph (Fin 162)} {T P : Finset (Fin 162)}
  {z : Fin 162} {D : Fin 162 → Finset (Fin 162)} {k l : ℕ} {p : ℤ}

theorem length162 (s : Series 20 20 16 G T z D P l p) : (P \ T).card = l := s.length

theorem suffix162 (s : Series 20 20 16 G T z D P l p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 20)
    (len : (univ \ T).card = k) (sub : univ \ T ⊆ liveSet G univ) :
    base162 k ≤ energy G P + 8*((univ \ P).card : ℤ) ∧
    base162 k - discount162 (supportSize G) k ≤ energy G P +
      8*((univ \ P).card : ℤ) - (∑ x ∈ P \ T, 2*extraAt G (D x) x) := by
  exact s.suffix_price h4 cap (by decide) (by decide) (by decide)
    (fun _ w => (intrinsic20 h4 w).1) (fun _ w => (intrinsic20 h4 w).2) len sub

/-- Rows with high preterminal score are exactly the deleted prefix.
The remaining preterminal rows must fund the suffix's excess charge. -/
theorem threshold162 (s : Series 20 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 20)
    (sub : univ \ T ⊆ liveSet G univ) {r : ℤ}
    (low : ∀ y ∈ liveSet G T, -r < adaptiveScore 20 G T y) :
    let A := early 20 G T D r
    let late := ∑ x ∈ (univ \ T) \ A, 2*extraAt G (D x) x
    let c := (∑ y ∈ liveSet G univ \ A, max 0 (liveCapacity 20 G (r-1) y)) + 8*(A.card:ℤ)
    let t := (∑ y ∈ liveSet G univ \ A, (extraAt G univ y - weight 20 G r y)) +
      (∑ x ∈ A, into (bare G) (liveSet G univ) x) + 8*(A.card:ℤ)
    base162 k ≤ c ∧ base162 k ≤ t ∧
      base162 k-discount162 (supportSize G) k ≤ c-late ∧
      base162 k-discount162 (supportSize G) k ≤ t-late := by
  exact s.threshold_price h4 cap (by decide) (by decide) (by decide)
    (fun _ w => (intrinsic20 h4 w).1) (fun _ w => (intrinsic20 h4 w).2) sub low

#print axioms length162
#print axioms suffix162
#print axioms threshold162
end
end Erdos151.Cap20
