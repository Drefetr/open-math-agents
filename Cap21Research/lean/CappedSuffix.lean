import CappedFit177
import Suffix179

/-! An independent charge in every suffix of a deletion series.
    Both loss indicators in excess_step can fire, but even together
    they leave at least min(e,8) beyond the base drop when β ≥ 16. -/
namespace Erdos151.Cap21.Capped
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q : ℕ} {β : ℤ} {G : SimpleGraph (Fin n)} {T P : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)} {k l : ℕ} {p : ℤ}

theorem suffix (s : Series C q β G T z D P l p)
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (hb : 16 ≤ β)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q) :
    seriesBase β l + (∑ x ∈ P \ T, clipped (extraAt G (D x) x)) ≤ energy G P := by
  unfold seriesBase
  induction s with
  | stop hz lo en eq => simpa using en
  | @step P i x p hx _ eq next ih =>
    obtain ⟨a,b,la,lb,_,_,drop⟩ := excess_step h4 sz fl hx le_rfl
    have nn := (deficit_bounds h4 cap (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)).1
    have pay : energy G (P.erase x) + 8 + clipped (extraAt G P x) ≤ energy G P := by
      unfold clipped
      rcases show a = 0 ∨ a = 1 by omega with h | h <;>
        rcases show b = 0 ∨ b = 1 by omega with f | f <;>
        simp only [h,f,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one] at drop <;> omega
    have h : x ∈ P \ T := mem_sdiff.mpr ⟨hx.mem,fun t => (mem_erase.mp (next.last.1 t)).1 rfl⟩
    rw [← add_sum_erase _ _ h,show (P \ T).erase x = P.erase x \ T by
      apply Finset.ext; intro y; simp only [mem_sdiff,mem_erase,and_assoc],eq]
    omega

theorem threshold (s : Series C q β G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (hb : 16 ≤ β)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (sub : univ \ T ⊆ liveSet G univ) {r : ℤ}
    (low : ∀ y ∈ liveSet G T, -r < adaptiveScore C G T y) :
    let A := early C G T D r
    let late := ∑ x ∈ (univ \ T) \ A, clipped (extraAt G (D x) x)
    let c := (∑ y ∈ liveSet G univ \ A, max 0 (liveCapacity C G (r-1) y)) + 8*(A.card:ℤ)
    let t := (∑ y ∈ liveSet G univ \ A, (extraAt G univ y - weight C G r y)) +
      (∑ x ∈ A, into (bare G) (liveSet G univ) x) + 8*(A.card:ℤ)
    seriesBase β k ≤ c ∧ seriesBase β k ≤ t ∧
      seriesBase β k-0 ≤ c-late ∧ seriesBase β k-0 ≤ t-late := by
  obtain ⟨Q,l,b,path,_,mask,quiet⟩ := s.threshold low
  change univ \ Q = early C G T D r at mask
  have erased : univ \ Q ⊆ liveSet G univ := by
    rw [mask]
    exact (filter_subset ..).trans sub
  have e1 := capacity_prefix erased quiet
  have e2 := touch_prefix h4 cap erased quiet
  have h := suffix path h4 cap hb sz fl
  have len := Series.length s
  have size := Series.length path
  have eq : (univ \ Q).card + l = k := by
    rw [card_sdiff_of_subset path.last.1] at size
    rw [card_sdiff_of_subset (subset_univ T)] at len
    rw [card_sdiff_of_subset (subset_univ _)]
    have := card_le_card (subset_univ Q)
    have := card_le_card path.last.1
    omega
  have nn : 0 ≤ ∑ x ∈ Q \ T, clipped (extraAt G (D x) x) :=
    sum_nonneg fun _ _ => Int.natCast_nonneg _
  dsimp only
  rw [← mask,show (univ \ T) \ (univ \ Q) = Q \ T by apply Finset.ext; intro y; simp [and_comm]]
  unfold seriesBase at *
  omega

#print axioms suffix
#print axioms threshold
end
end Erdos151.Cap21.Capped
