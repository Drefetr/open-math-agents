import CappedSuffix
import HostPrice21
import Suffix179

/-! A shared indicator for large losses and a capacity computed
from the bare degree at the actual later stage. -/
namespace Erdos151.Cap21.Reach
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C q : ℕ} {β : ℤ} {G : SimpleGraph (Fin n)} {T P : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)} {k l : ℕ} {p : ℤ}

def large (G : SimpleGraph (Fin n)) (D : Fin n → Finset (Fin n)) (x : Fin n) : Bool :=
  decide (12 ≤ (liveSet G (D x) \ liveSet G ((D x).erase x)).card)

def drop (f : Bool) (e : ℤ) : ℤ := Capped.clipped e + if f then 0 else e

def remnant (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n)
    (D : Fin n → Finset (Fin n)) (x : Fin n) :=
  into (bare G) (if x ∈ T.erase z then T.erase z else D x) x

theorem count (s : Series C q β G T z D P l p) :
    q+l+11*(∑ x ∈ P \ T, if large G D x then 1 else 0 : ℕ) ≤ (liveSet G P).card := by
  induction s with
  | stop hz lo en eq => simpa using lo
  | @step P i x p hx _ eq next ih =>
    have h : x ∈ P \ T := mem_sdiff.mpr ⟨hx.mem,fun t => (mem_erase.mp (next.last.1 t)).1 rfl⟩
    rw [← add_sum_erase _ _ h,show (P \ T).erase x = P.erase x \ T by
      apply Finset.ext; intro y; simp only [mem_sdiff,mem_erase,and_assoc]]
    have size := card_sdiff_add_card_eq_card (liveSet_subset (G:=G) (erase_subset x P))
    have shrink := liveSet_card_step hx
    simp only [large,eq,decide_eq_true_eq] at *
    split <;> omega

private theorem pending (s : Series C q β G T z D P l p) {x} (h : x ∈ P \ T.erase z) :
    D x ⊆ P := by
  induction s with
  | stop hz lo en eq =>
    have : x = z := by by_contra ne; exact (mem_sdiff.mp h).2 (mem_erase.mpr ⟨ne,(mem_sdiff.mp h).1⟩)
    rw [this,eq]
  | @step P i y p hy _ eq next ih =>
    by_cases e : x = y
    · rw [e,eq]
    exact (ih (mem_sdiff.mpr ⟨mem_erase.mpr ⟨e,(mem_sdiff.mp h).1⟩,
      (mem_sdiff.mp h).2⟩)).trans (erase_subset ..)

theorem suffix (s : Series C q β G T z D P l p)
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (hb : 16 ≤ β)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q) :
    seriesBase β l + (∑ x ∈ P \ T, drop (large G D x) (extraAt G (D x) x)) ≤ energy G P := by
  unfold seriesBase
  induction s with
  | stop hz lo en eq => simpa using en
  | @step P i x p hx _ eq next ih =>
    obtain ⟨a,b,la,lb,_,_,cost⟩ := excess_step h4 sz fl hx le_rfl
    have nn := (deficit_bounds h4 cap (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)).1
    have pay : energy G (P.erase x) + 8 + drop (large G D x) (extraAt G P x) ≤ energy G P := by
      unfold drop Capped.clipped
      simp only [large,eq,decide_eq_true_eq]
      split
      case isFalse h => have := energy_erase_small h4 hx (by omega); omega
      rcases show a = 0 ∨ a = 1 by omega with h | h <;>
        rcases show b = 0 ∨ b = 1 by omega with f | f <;>
        simp only [h,f,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one] at cost <;> omega
    have h : x ∈ P \ T := mem_sdiff.mpr ⟨hx.mem,fun t => (mem_erase.mp (next.last.1 t)).1 rfl⟩
    rw [← add_sum_erase _ _ h,show (P \ T).erase x = P.erase x \ T by
      apply Finset.ext; intro y; simp only [mem_sdiff,mem_erase,and_assoc]]
    rw [eq] at *
    omega

theorem threshold (s : Series C q β G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (hb : 16 ≤ β)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (sub : univ \ T ⊆ liveSet G univ) {r : ℤ}
    (low : ∀ y ∈ liveSet G T, -r < adaptiveScore C G T y) :
    let A := early C G T D r
    let late := ∑ x ∈ (univ \ T) \ A, drop (large G D x) (extraAt G (D x) x)
    let c := (∑ y ∈ liveSet G univ \ A, max 0 (min (extraAt G univ y) ((r-1+2*((C:ℤ)-8-remnant G T z D y))/3))) + 8*(A.card:ℤ)
    let t := (∑ y ∈ liveSet G univ \ A, (extraAt G univ y - weight C G r y)) +
      (∑ x ∈ A, into (bare G) (liveSet G univ) x) + 8*(A.card:ℤ)
    seriesBase β k ≤ c ∧ seriesBase β k ≤ t ∧
      seriesBase β k-0 ≤ c-late ∧ seriesBase β k-0 ≤ t-late := by
  obtain ⟨Q,l,b,path,_,mask,quiet⟩ := s.threshold low
  change univ \ Q = early C G T D r at mask
  have erased : univ \ Q ⊆ liveSet G univ := by
    rw [mask]
    exact (filter_subset ..).trans sub
  have e1 : energy G Q ≤ ∑ y ∈ liveSet G univ \ (univ \ Q),
      max 0 (min (extraAt G univ y) ((r-1+2*((C:ℤ)-8-remnant G T z D y))/3)) := by
    have inc : liveSet G Q ⊆ liveSet G univ \ (univ \ Q) := fun y hy =>
      mem_sdiff.mpr ⟨liveSet_subset (subset_univ Q) hy,fun h => (mem_sdiff.mp h).2 (mem_filter.mp hy).1⟩
    rw [energy_sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg inc (fun _ _ _ => le_max_left ..))
    apply sum_le_sum
    intro y hy
    have sub' : (if y ∈ T.erase z then T.erase z else D y) ⊆ Q := by
      split
      · exact (erase_subset ..).trans path.last.1
      · exact pending path (mem_sdiff.mpr ⟨(mem_filter.mp hy).1,by assumption⟩)
    have b : remnant G T z D y ≤ into (bare G) Q y := into_mono _ sub' _
    have bound := quiet y hy
    have marks := into_mono (markedGraph G) (liveSet_subset (G:=G) (subset_univ Q)) y
    unfold adaptiveScore gapAt shortfall deficit extraAt at *
    omega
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
  have nn : 0 ≤ ∑ x ∈ Q \ T, drop (large G D x) (extraAt G (D x) x) :=
    by
      apply sum_nonneg
      intro x hx
      have a := (path.pre hx).2.1
      have nn := (deficit_bounds h4 cap (mem_filter.mpr ⟨a.mem,a⟩ : x ∈ liveSet G (D x))).1
      unfold drop Capped.clipped
      split <;> omega
  dsimp only
  rw [← mask,show (univ \ T) \ (univ \ Q) = Q \ T by apply Finset.ext; intro y; simp [and_comm]]
  unfold seriesBase at *
  omega

#print axioms suffix
#print axioms threshold
end
end Erdos151.Cap21.Reach
