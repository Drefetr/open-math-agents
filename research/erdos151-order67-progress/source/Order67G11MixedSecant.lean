import Order67G11MixedCheck
import Order67G11OfferLink
import Order67G11LowPoint

/-! Bound the prices paid at a marked source by the secant through
the two possible extreme link degrees. -/
namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna LinkBounds
open scoped Classical

/-- It suffices to check nonnegative, nondecreasing first differences. -/
theorem mixed_price_properties (P : Nat → Nat → Nat)
    (steps : ∀ t z, t ≤ 13 → z < 26 → P z t ≤ P (z+1) t ∧
      (z+1 < 26 → 2 * P (z+1) t ≤ P z t + P (z+2) t)) :
    (∀ t z z', t ≤ 13 → z ≤ z' → z' ≤ 26 → P z t ≤ P z' t) ∧
    (∀ t a z b, t ≤ 13 → a ≤ z → z ≤ b → b ≤ 26 →
      (b-a)*P z t ≤ (b-z)*P a t + (z-a)*P b t) := by
  constructor
  · intro t z z' ht h hz
    induction z',h using Nat.le_induction with
    | base => exact le_rfl
    | succ i hi ih => exact (ih (by omega)).trans (steps t i ht (by omega)).1
  intro t a z b ht az zb hb
  let f (x : Nat) := P x t
  let diff (x : Nat) := f (x+1) - f x
  have step (i : Nat) (hi : i < 26) : f (i+1) = f i + diff i :=
    (Nat.add_sub_of_le (steps t i ht hi).1).symm
  have inc (i j : Nat) (ij : i ≤ j) (hj : j < 26) : diff i ≤ diff j := by
    induction j,ij using Nat.le_induction with
    | base => exact le_rfl
    | succ x hx ih =>
      have h : 2*f (x+1) ≤ f x + f (x+2) := (steps t x ht (by omega)).2 hj
      rw [show x+2=x+1+1 by omega] at h
      exact (ih (by omega)).trans (by dsimp [diff]; omega)
  by_cases eq : z = b
  · subst b; simp
  have left (i : Nat) (ai : a ≤ i) (iz : i ≤ z) :
      f i ≤ f a + (i-a)*diff z := by
    induction i,ai using Nat.le_induction with
    | base => simp
    | succ j ha ih =>
      rw [step j (by omega),show j+1-a=j-a+1 by omega,add_mul,one_mul,← add_assoc]
      exact Nat.add_le_add (ih (by omega)) (inc j z (by omega) (by omega))
  have right (i : Nat) (zi : z ≤ i) (hi : i ≤ 26) :
      f z + (i-z)*diff z ≤ f i := by
    induction i,zi using Nat.le_induction with
    | base => simp
    | succ j hz ih =>
      rw [step j (by omega),show j+1-z=j-z+1 by omega,add_mul,one_mul,← add_assoc]
      exact Nat.add_le_add (ih (by omega)) (inc z j hz (by omega))
  change (b-a)*f z ≤ (b-z)*f a + (z-a)*f b
  rw [show b-a=b-z+(z-a) by omega]
  have l := Nat.mul_le_mul_left (b-z) (left z az le_rfl)
  have r := Nat.mul_le_mul_left (z-a) (right b zb hb)
  nlinarith only [l,r]

private theorem mixed_gap_sums {α : Type} [Fintype α] (f : α → Nat) (δ k h : Nat)
    (card : Fintype.card α = h) (lo : ∀ x, δ ≤ f x) (hi : ∀ x, f x ≤ k) :
    (∑ x, (k-f x)) + ∑ x, f x = h*k ∧ (∑ x, (f x-δ)) + h*δ = ∑ x, f x := by
  constructor
  · rw [← sum_add_distrib]
    simp only [Nat.sub_add_cancel (hi _),sum_const,card_univ,card,smul_eq_mul]
  · have eq : h*δ = ∑ _x : α, δ := by rw [sum_const,card_univ,card,smul_eq_mul]
    rw [eq,← sum_add_distrib]
    simp only [Nat.sub_add_cancel (lo _)]


private theorem mixed_sum_core {α : Type} [Fintype α] (f : α → Nat)
    (h k m A t : Nat) (P : Nat → Nat → Nat)
    (mono : ∀ t z z', t ≤ 13 → z ≤ z' → z' ≤ 26 → P z t ≤ P z' t)
    (sec : ∀ t a z b, t ≤ 13 → a ≤ z → z ≤ b → b ≤ 26 →
      (b-a)*P z t ≤ (b-z)*P a t + (z-a)*P b t)
    (ht : t ≤ 13) (ha : A ≤ 26) (ka : k ≤ A)
    (card : Fintype.card α = h) (lo : ∀ x, (h-2)/k+1 ≤ f x) (hi : ∀ x, f x ≤ k)
    (total : 2*m ≤ ∑ x, f x) :
    (∑ x, P (A-f x) t) ≤ mixedExcess h k m (P (A-((h-2)/k+1)) t) (P (A-k) t) := by
  let δ := (h-2)/k+1
  let D := P (A-δ) t
  let R := P (A-k) t
  by_cases kd : k ≤ δ
  · have eq (x : α) : f x = k := le_antisymm (hi x) (kd.trans (lo x))
    simp only [mixedExcess,show k ≤ (h-2)/k+1 from kd,if_true,eq,sum_const,
      card_univ,smul_eq_mul,card,le_refl]
  have pos : 0 < k-δ := by omega
  have le : R ≤ D := mono t _ _ ht (by omega) ((Nat.sub_le A δ).trans ha)
  have line (x : α) (_ : x ∈ univ) :
      (k-δ)*P (A-f x) t ≤ (f x-δ)*R + (k-f x)*D := by
    have lx : δ ≤ f x := lo x
    have ux := hi x
    have bound := sec t (A-k) (A-f x) (A-δ) ht (by omega) (by omega) ((Nat.sub_le A δ).trans ha)
    rw [show A-δ-(A-k)=k-δ by omega, show A-δ-(A-f x)=f x-δ by omega,
      show A-f x-(A-k)=k-f x by omega] at bound
    exact bound
  have bound := sum_le_sum line
  rw [← mul_sum,sum_add_distrib,← sum_mul,← sum_mul,mul_comm (k-δ)] at bound
  have gaps := mixed_gap_sums f δ k h card lo hi
  unfold mixedExcess
  rw [if_neg (show ¬ k ≤ (h-2)/k+1 from kd)]
  apply (Nat.le_div_iff_mul_le pos).mpr
  apply bound.trans
  have inc := Nat.mul_le_mul_right R
    (show (∑ x, (f x-δ)) ≤ (2*m-h*δ) + ((∑ x, f x)-2*m) by omega)
  rw [add_mul] at inc
  have order := Nat.mul_le_mul_left ((∑ x, f x)-2*m) le
  change _ ≤ (h*k-2*m)*D + (2*m-h*δ)*R
  rw [show h*k-2*m=(∑ x, (k-f x))+((∑ x, f x)-2*m) by omega,add_mul]
  omega


variable {n s : Nat} (G : SimpleGraph (Fin n)) (X : ∀ y, SharedRoot G y s) (P : Nat → Nat → Nat)
    (mono : ∀ t z z', t ≤ 13 → z ≤ z' → z' ≤ 26 → P z t ≤ P z' t)
    (sec : ∀ t a z b, t ≤ 13 → a ≤ z → z ≤ b → b ≤ 26 →
      (b-a)*P z t ≤ (b-z)*P a t + (z-a)*P b t)
    (hd : ∀ y, G.degree y ≤ 13)

include mono sec hd in
theorem mixed_source_bound (y : Fin n) (m u : Nat) (t : u ≤ 13)
    (edges : m ≤ (X y).link.edgeFinset.card) :
    (∑ v ∈ markedNbrs G y, P (markedPrice G X y v) u) ≤
      mixedCost P (G.degree y) (bareDegree G y) (X y).I.card
        m u := by
  let h := (markedNbrs G y).card
  let b := bareDegree G y
  let k := (X y).I.card
  have part : G.degree y = b+h := original_partition G y
  have d := hd y
  have he : G.degree y - bareDegree G y = h := by dsimp [b] at part; omega
  have hi := triangle_free_link_degrees (X y).F (X y).tri (X y).mx
  have kd : k = (X y).A.card := by dsimp [k]; rw [(X y).image_eq,card_map]
  have ka : k ≤ h-1 := by
    have lu := (X y).lookup
    rw [he] at lu
    unfold linkProfile at lu
    split_ifs at lu <;> first | contradiction | dsimp [k]; omega
  have bd : ∀ x, (h-2)/k+1 ≤ (X y).link.degree x := by
    intro x
    rw [← (X y).iso.degree_eq,kd]
    have reach := two_step_degree_bound (X y).F
      (diameter_two_of_maximal (X y).tri (X y).sat) hi ((X y).iso x)
    have small := ((X y).iso x).isLt
    have phys : markedDegree (labelOriginal G) y = h := marked_original_card G y
    have ne : h ≠ 1 := marked_original_ne_one G y
    have pos : 0 < (X y).A.card := by
      by_contra! zero
      rw [show (X y).A.card=0 by omega,mul_zero] at reach
      omega
    exact (Nat.div_lt_iff_lt_mul pos).mpr (by omega)
  have top (x) : (X y).link.degree x ≤ k := by
    rw [← (X y).iso.degree_eq,kd]
    exact hi _
  have tot : 2*m ≤ ∑ x, (X y).link.degree x := by
    rw [(X y).link.sum_degrees_eq_twice_card_edges]
    exact Nat.mul_le_mul_left _ edges
  have upper := mixed_sum_core (fun x => (X y).link.degree x) h k m (2*b+h-1)
    u P mono sec t (by omega) (by omega)
    (Fintype.card_coe (markedNbrs G y)) bd top tot
  unfold mixedCost
  rw [he,sum_subtype (markedNbrs G y) (fun _ => Iff.rfl)]
  refine le_trans (sum_le_sum ?_) upper
  intro x _
  unfold markedPrice
  rw [dif_pos x.property]
  have ht := top x
  have px := x.property
  have pos : 0 < h := card_pos.mpr ⟨_,px⟩
  change P (2*b+(h-1-(X y).link.degree x)) _ ≤ P (2*b+h-1-(X y).link.degree x) _
  rw [show 2*b+(h-1-(X y).link.degree x) = 2*b+h-1-(X y).link.degree x by omega]

include mono sec hd in
private theorem mixed_source (y : Fin n) :
    (∑ v ∈ markedNbrs G y, P (markedPrice G X y v) (highBareContacts G y)) ≤
      mixedCost P (G.degree y) (bareDegree G y) (X y).I.card
        (fullLow (G.degree y-bareDegree G y) (X y).I.card (X y).low) (highBareContacts G y) :=
  mixed_source_bound G X P mono sec hd y _ _
    (by
      have ht : highBareContacts G y ≤ bareDegree G y :=
        card_le_card (filter_subset_filter (Bare G y) (subset_univ _))
      have := original_partition G y
      have := hd y
      omega)
    (full_low_le (X y))

include mono sec hd in
theorem mixed_sum_le :
    (∑ v, ∑ y ∈ markedNbrs G v, Int.ofNat (P (markedPrice G X y v) (highBareContacts G y))) ≤
    ∑ y, Int.ofNat (mixedCost P (G.degree y) (bareDegree G y) (X y).I.card
      (fullLow (G.degree y-bareDegree G y) (X y).I.card (X y).low) (highBareContacts G y)) := by
  have as_filter (v : Fin n) :
      (∑ y ∈ markedNbrs G v, Int.ofNat (P (markedPrice G X y v) (highBareContacts G y))) =
        ∑ y, if v ∈ markedNbrs G y then
          Int.ofNat (P (markedPrice G X y v) (highBareContacts G y)) else 0 := by
    rw [← sum_filter]
    congr 1
    ext y
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,low_marked_flip G h⟩,
      fun h => low_marked_flip G (mem_filter.mp h).2⟩
  simp_rw [as_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simpa only [Int.ofNat_eq_natCast,Nat.cast_sum] using
    Int.ofNat_le.mpr (mixed_source G X P mono sec hd y)

/-- The price column may be chosen separately at each marked source.
Its flag is unchanged when the incidence sum is transposed. -/
theorem flagged_sum_le (G : SimpleGraph (Fin n)) (X : ∀ v, SharedRoot G v s)
    (P : Bool → Nat → Nat → Nat) (F : Fin n → Bool)
    (steps : ∀ f t z, t ≤ 13 → z < 26 → P f z t ≤ P f (z+1) t ∧
      (z+1 < 26 → 2 * P f (z+1) t ≤ P f z t + P f (z+2) t))
    (hd : ∀ y, G.degree y ≤ 13) :
    (∑ v, ∑ y ∈ markedNbrs G v,
      Int.ofNat (P (F y) (markedPrice G X y v) (highBareContacts G y))) ≤
    ∑ y, Int.ofNat (mixedCost (P (F y)) (G.degree y) (bareDegree G y) (X y).I.card
      (fullLow (G.degree y-bareDegree G y) (X y).I.card (X y).low) (highBareContacts G y)) := by
  have as_filter (v : Fin n) :
      (∑ y ∈ markedNbrs G v, Int.ofNat (P (F y) (markedPrice G X y v) (highBareContacts G y))) =
        ∑ y, if v ∈ markedNbrs G y then
          Int.ofNat (P (F y) (markedPrice G X y v) (highBareContacts G y)) else 0 := by
    rw [← sum_filter]
    congr 1
    ext y
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _,low_marked_flip G h⟩,
      fun h => low_marked_flip G (mem_filter.mp h).2⟩
  simp_rw [as_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro y _
  obtain ⟨increasing,convex⟩ := mixed_price_properties (P (F y)) (steps (F y))
  rw [← sum_filter,filter_mem_eq_inter,univ_inter]
  simpa only [Int.ofNat_eq_natCast,Nat.cast_sum] using
    Int.ofNat_le.mpr (mixed_source G X (P (F y)) increasing convex hd y)

#print axioms flagged_sum_le
#print axioms mixed_price_properties
#print axioms mixed_sum_le
end Erdos151.Order67.G11
