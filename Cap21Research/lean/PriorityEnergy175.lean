import PriorityRun175

/-! The energy bills depend on the order of erasures only through the
actual live sets. Above the terminal maximum, a late vertex has two
capacity bounds, using its remaining or initial bare degree. -/
namespace Erdos151.Cap21.Priority
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

open Reach (drop large remnant)
open private Erdos151.Adaptive.transpose_bare from Touch

variable {n C q : ℕ} {β : ℤ} {G : SimpleGraph (Fin n)} {T P : Finset (Fin n)}
  {z : Fin n} {D : Fin n → Finset (Fin n)} {k l : ℕ} {p : ℤ}

theorem Run.length (s : Run C q β G T z D P l p) : (P \ T).card = l := by
  induction s with
  | stop => simp
  | @step P i x p hx _ _ next ih =>
    have h : x ∈ P \ T := mem_sdiff.mpr ⟨hx.mem,fun t => (mem_erase.mp (next.last.1 t)).1 rfl⟩
    rw [← card_erase_add_one h,show (P \ T).erase x = P.erase x \ T by
      apply Finset.ext; intro y; simp only [mem_sdiff,mem_erase,and_assoc],ih]

/-- Two counters for the entire suffix, using the actual selected excess. -/
private theorem booked (s : Run C q β G T z D P l p)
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

theorem Run.suffix_price (s : Run C q β G T z D P l p)
    (h4 : G.CliqueFree 4) (cap : graphCap G C)
    (hc : 8 ≤ C) (hq : 2 ≤ q) (hb : 8 ≤ β)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (len : (univ \ T).card = k) (sub : univ \ T ⊆ liveSet G univ) :
    seriesBase β k ≤ energy G P + 8*((univ \ P).card : ℤ) ∧
    seriesBase β k - seriesDiscount C q β (supportSize G) k ≤ energy G P +
      8*((univ \ P).card : ℤ) - (∑ x ∈ P \ T, 2*extraAt G (D x) x) := by
  obtain ⟨a,b,ha,hb,lo,pay⟩ := booked s h4 cap hb sz fl
  have size := Run.length s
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

theorem suffix175 (s : Run 21 20 16 G T z D P l p)
    (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (len : (univ \ T).card = k) (sub : univ \ T ⊆ liveSet G univ) :
    base179 k ≤ energy G P + 8*((univ \ P).card : ℤ) ∧
    base179 k - discount179 (supportSize G) k ≤ energy G P +
      8*((univ \ P).card : ℤ) - (∑ x ∈ P \ T, 2*extraAt G (D x) x) := by
  exact s.suffix_price h4 cap (by decide) (by decide) (by decide)
    (fun _ w => (intrinsic20 h4 w).1) (fun _ w => (intrinsic20 h4 w).2) len sub

theorem count (s : Run C q β G T z D P l p) :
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

private theorem pending (s : Run C q β G T z D P l p) {x} (h : x ∈ P \ T.erase z) :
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

theorem suffix (s : Run C q β G T z D P l p)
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

theorem threshold (s : Run C q β G T z D univ k p)
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (hb : 16 ≤ β)
    (sz : OrderFloor G q) (fl : ∀ Q, Witness G Q → β ≤ exc Q)
    (_sub : univ \ T ⊆ liveSet G univ) {r : ℤ}
    (low : ∀ y ∈ liveSet G T, -r < priorityScore C G T y) :
    let A := frontSet C G T D r
    let late := ∑ x ∈ (univ \ T) \ A, drop (large G D x) (extraAt G (D x) x)
    let c := (∑ y ∈ liveSet G univ \ A, max 0 (min (extraAt G univ y) ((r-1-remnant G T z D y)/2))) + 8*(A.card:ℤ)
    let t := (∑ y ∈ liveSet G univ \ A, max 0 (min (extraAt G univ y) ((r-1-into (bare G) univ y)/2))) +
      (∑ x ∈ A, into (bare G) (liveSet G univ) x) + 8*(A.card:ℤ)
    seriesBase β k ≤ c ∧ seriesBase β k ≤ t ∧
      seriesBase β k-0 ≤ c-late ∧ seriesBase β k-0 ≤ t-late := by
  obtain ⟨Q,l,b,path,_,mask,quiet⟩ := s.threshold low
  change univ \ Q = frontSet C G T D r at mask
  have e1 : energy G Q ≤ ∑ y ∈ liveSet G univ \ (univ \ Q),
      max 0 (min (extraAt G univ y) ((r-1-remnant G T z D y)/2)) := by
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
    unfold priorityScore extraAt at *
    omega
  have e2 : energy G Q ≤
      (∑ y ∈ liveSet G univ \ (univ \ Q),
        max 0 (min (extraAt G univ y) ((r-1-into (bare G) univ y)/2))) +
        ∑ x ∈ univ \ Q, into (bare G) (liveSet G univ) x := by
    have inc : liveSet G Q ⊆ liveSet G univ \ (univ \ Q) := fun y hy =>
      mem_sdiff.mpr ⟨liveSet_subset (subset_univ Q) hy,fun h => (mem_sdiff.mp h).2 (mem_filter.mp hy).1⟩
    rw [energy_sum]
    refine le_trans ?_ (add_le_add (sum_le_sum_of_subset_of_nonneg inc
      (fun _ _ _ => le_max_left ..)) (Erdos151.Adaptive.transpose_bare G Q))
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro y hy
    have split : into (bare G) (univ \ Q) y + into (bare G) Q y =
        into (bare G) univ y := sum_sdiff (subset_univ _)
    have nn := into_nonneg (bare G) (univ \ Q) y
    have bound := quiet y hy
    have marks := into_mono (markedGraph G) (liveSet_subset (G:=G) (subset_univ Q)) y
    unfold priorityScore extraAt at *
    omega
  have h := suffix path h4 cap hb sz fl
  have len := Run.length s
  have size := Run.length path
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
end Erdos151.Cap21.Priority
