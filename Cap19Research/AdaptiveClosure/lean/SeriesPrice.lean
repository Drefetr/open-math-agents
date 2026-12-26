import Selection
import PrefixEnergy

/-! The four trajectory inequalities for every cap, floor pair and signed
threshold. One time label per erased row serves all thresholds. -/
namespace Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

def seriesBase (β : ℤ) (k : ℕ) := β + 8*(k:ℤ)

def seriesDiscount (C q : ℕ) (β : ℤ) (s k : ℕ) : ℤ :=
  let gap := s-q-k
  ((C:ℤ)-8)*((gap/11:ℕ):ℤ) + max 0 ((C:ℤ)-β)*((gap/(q-1):ℕ):ℤ)

variable {n C q : ℕ} {β : ℤ} {G : SimpleGraph (Fin n)} {T P : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)} {k l : ℕ} {p : ℤ}

theorem Series.length (s : Series C q β G T z D P l p) : (P \ T).card = l := by
  induction s with
  | stop => simp
  | @step P i x p hx _ _ next ih =>
    have h : x ∈ P \ T := mem_sdiff.mpr ⟨hx.mem,fun t => (mem_erase.mp (next.last.1 t)).1 rfl⟩
    rw [← card_erase_add_one h,show (P \ T).erase x = P.erase x \ T by
      apply Finset.ext; intro y; simp only [mem_sdiff,mem_erase,and_assoc],ih]

/-- Two counters for the entire suffix, using the actual selected excess. -/
private theorem booked (s : Series C q β G T z D P l p)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hb : 8 ≤ β)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q) :
    ∃ a b : ℕ, q+l+11*a ≤ (liveSet G P).card ∧ q+l+(q-1)*b ≤ (liveSet G P).card ∧
      seriesBase β l ≤ energy G P ∧
      seriesBase β l + (∑ x ∈ P \ T, 2*extraAt G (D x) x) ≤ energy G P + ((C:ℤ)-8)*(a:ℤ)+max 0 ((C:ℤ)-β)*b := by
  unfold seriesBase
  induction s with
  | stop hz lo en eq => exact ⟨0,0,by simpa,by simpa,by simpa,by simpa⟩
  | @step P i x p hx _ eq next ih =>
    obtain ⟨A,B,ha,ht,lo,pay⟩ := ih
    obtain ⟨a,b,la,lb,ca,cb,drop⟩ := excess_step h4 sz fl hx le_rfl
    obtain ⟨nn,top⟩ := deficit_bounds h4 cap (mem_filter.mpr ⟨hx.mem,hx⟩ : x ∈ liveSet G P)
    have := into_nonneg (bare G) P x
    unfold deficit at top
    have price : 2*extraAt G P x - ((C:ℤ)-8)*(a:ℤ) - max 0 ((C:ℤ)-β)*b ≤ energy G P - energy G (P.erase x) - 8 ∧
        8 + energy G (P.erase x) ≤ energy G P := by
      rcases show a = 0 ∨ a = 1 by omega with h | h <;>
        rcases show b = 0 ∨ b = 1 by omega with f | f <;>
        simp only [h,f,Nat.cast_zero,Nat.cast_one,mul_zero,mul_one] at drop ⊢ <;> omega
    refine ⟨a+A,b+B,by omega,by rw [Nat.mul_add]; omega,by omega,?_⟩
    have h : x ∈ P \ T := mem_sdiff.mpr ⟨hx.mem,fun t => (mem_erase.mp (next.last.1 t)).1 rfl⟩
    rw [← add_sum_erase _ _ h,show (P \ T).erase x = P.erase x \ T by
      apply Finset.ext; intro y; simp only [mem_sdiff,mem_erase,and_assoc],eq]
    simp only [Nat.cast_add,Nat.cast_one,mul_add]
    omega

theorem Series.suffix_price (s : Series C q β G T z D P l p)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hc : 8 ≤ C) (hq : 2 ≤ q) (hb : 8 ≤ β)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (len : (univ \ T).card = k) (sub : univ \ T ⊆ liveSet G univ) :
    seriesBase β k ≤ energy G P + 8*((univ \ P).card : ℤ) ∧
    seriesBase β k - seriesDiscount C q β (supportSize G) k ≤ energy G P +
      8*((univ \ P).card : ℤ) - (∑ x ∈ P \ T, 2*extraAt G (D x) x) := by
  obtain ⟨a,b,ha,hb,lo,pay⟩ := booked s h4 cap hb sz fl
  have size := Series.length s
  rw [card_sdiff_of_subset s.last.1] at size
  rw [card_sdiff_of_subset (subset_univ T)] at len
  have inc : liveSet G P ⊆ liveSet G univ \ (univ \ P) := by
    intro y hy
    exact mem_sdiff.mpr ⟨liveSet_subset (subset_univ _) hy,
      fun mem => (mem_sdiff.mp mem).2 (mem_filter.mp hy).1⟩
  have erased : univ \ P ⊆ liveSet G univ :=
    (sdiff_subset_sdiff (Subset.refl _) s.last.1).trans sub
  have card := card_le_card inc
  rw [card_sdiff_of_subset erased,root_live] at card
  change (liveSet G P).card ≤ supportSize G - (univ \ P).card at card
  have eq : (univ \ P).card + l = k := by
    rw [card_sdiff_of_subset (subset_univ _)]
    have := card_le_card (subset_univ P)
    have := card_le_card s.last.1
    omega
  unfold seriesBase at *
  unfold seriesDiscount
  dsimp only
  let gap := supportSize G - q - k
  have first : a ≤ gap/11 := by unfold gap; omega
  have second : b ≤ gap/(q-1) := by
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    rw [Nat.mul_comm]
    unfold gap
    omega
  unfold gap at first second
  have := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr first) (show 0 ≤ (C:ℤ)-8 by omega)
  have := mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr second) (le_max_left 0 ((C:ℤ)-β))
  constructor
  · omega
  · apply sub_le_iff_le_add.mpr
    omega

/-- Rows with high preterminal score are exactly the deleted prefix.
The remaining preterminal rows must fund the suffix's excess charge. -/
theorem Series.threshold_price (s : Series C q β G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hc : 8 ≤ C) (hq : 2 ≤ q) (hb : 8 ≤ β)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (sub : univ \ T ⊆ liveSet G univ) {r : ℤ}
    (low : ∀ y ∈ liveSet G T, -r < adaptiveScore C G T y) :
    let A := early C G T D r
    let late := ∑ x ∈ (univ \ T) \ A, 2*extraAt G (D x) x
    let c := (∑ y ∈ liveSet G univ \ A, max 0 (liveCapacity C G (r-1) y)) + 8*(A.card:ℤ)
    let t := (∑ y ∈ liveSet G univ \ A, (extraAt G univ y - weight C G r y)) +
      (∑ x ∈ A, into (bare G) (liveSet G univ) x) + 8*(A.card:ℤ)
    seriesBase β k ≤ c ∧ seriesBase β k ≤ t ∧
      seriesBase β k-seriesDiscount C q β (supportSize G) k ≤ c-late ∧
      seriesBase β k-seriesDiscount C q β (supportSize G) k ≤ t-late := by
  obtain ⟨Q,l,b,path,_,mask,quiet⟩ := s.threshold low
  change univ \ Q = early C G T D r at mask
  have erased : univ \ Q ⊆ liveSet G univ := by
    rw [mask]
    exact (filter_subset ..).trans sub
  have energy1 := capacity_prefix erased quiet
  have energy2 := touch_prefix h4 cap erased quiet
  obtain ⟨a,h⟩ := Series.suffix_price path h4 cap hc hq hb sz fl (Series.length s) sub
  dsimp only
  rw [← mask,show (univ \ T) \ (univ \ Q) = Q \ T by apply Finset.ext; intro y; simp [and_comm]]
  refine ⟨?_,?_,?_,?_⟩ <;> omega

#print axioms Series.length
#print axioms Series.suffix_price
#print axioms Series.threshold_price
end
end Erdos151.Adaptive
