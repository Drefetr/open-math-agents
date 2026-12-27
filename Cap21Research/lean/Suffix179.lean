import SeriesPrice
import Bid179
import Intrinsic20
namespace Erdos151.Cap21
open Erdos151.Cap19 (Slice Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
variable {n : ℕ}

variable {G : SimpleGraph (Fin n)} {T P : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)} {k l : ℕ} {p : ℤ}

theorem length179 (s : Series 21 20 16 G T z D P l p) : (P \ T).card = l := s.length

theorem suffix179 (s : Series 21 20 16 G T z D P l p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (len : (univ \ T).card = k) (sub : univ \ T ⊆ liveSet G univ) :
    base179 k ≤ energy G P + 8*((univ \ P).card : ℤ) ∧
    base179 k - discount179 (supportSize G) k ≤ energy G P +
      8*((univ \ P).card : ℤ) - (∑ x ∈ P \ T, 2*extraAt G (D x) x) := by
  exact s.suffix_price h4 cap (by decide) (by decide) (by decide)
    (fun _ w => (intrinsic20 h4 w).1) (fun _ w => (intrinsic20 h4 w).2) len sub

/-- Rows with high preterminal score are exactly the deleted prefix.
The remaining preterminal rows must fund the suffix's excess charge. -/
theorem threshold179 (s : Series 21 20 16 G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (sub : univ \ T ⊆ liveSet G univ) {r : ℤ}
    (low : ∀ y ∈ liveSet G T, -r < adaptiveScore 21 G T y) :
    let A := early 21 G T D r
    let late := ∑ x ∈ (univ \ T) \ A, 2*extraAt G (D x) x
    let c := (∑ y ∈ liveSet G univ \ A, max 0 (liveCapacity 21 G (r-1) y)) + 8*(A.card:ℤ)
    let t := (∑ y ∈ liveSet G univ \ A, (extraAt G univ y - weight 21 G r y)) +
      (∑ x ∈ A, into (bare G) (liveSet G univ) x) + 8*(A.card:ℤ)
    base179 k ≤ c ∧ base179 k ≤ t ∧
      base179 k-discount179 (supportSize G) k ≤ c-late ∧
      base179 k-discount179 (supportSize G) k ≤ t-late := by
  exact s.threshold_price h4 cap (by decide) (by decide) (by decide)
    (fun _ w => (intrinsic20 h4 w).1) (fun _ w => (intrinsic20 h4 w).2) sub low

#print axioms length179
#print axioms suffix179
#print axioms threshold179
end
end Erdos151.Cap21
