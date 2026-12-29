import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.SetFamily.HarrisKleitman
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.Prod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring

/-! A finite list of strict simultaneous majorities.

A combinatorial variant of the rounding argument uses Harris–Kleitman
and the generating function for cell masks. It gives the same dimension
as the paper for each budget.
-/

open Finset

namespace Price58

namespace Majority

variable {α : Type*} [DecidableEq α] {β : Type*} [DecidableEq β]

/-- The part of label j covered by the cells indexed in s. -/
def picked (p : α → β) (s : Finset β) (j : Finset α) : Finset α :=
  j.filter (fun a => p a ∈ s)

omit [DecidableEq α] in
lemma picked_mono (p : α → β) {s t : Finset β} (h : s ⊆ t) (j : Finset α) :
    picked p s j ⊆ picked p t j := by
  intro a ha
  exact mem_filter.mpr ((mem_filter.mp ha).imp_right (@h _))

variable [Fintype β]

/-- Cell masks covering a strict majority of each nonempty label in X. -/
noncomputable def good (p : α → β) (X : Finset (Finset α)) : Finset (Finset β) := by
  classical
  exact univ.filter fun s => ∀ j ∈ X, j.Nonempty → j.card < 2 * (picked p s j).card

omit [DecidableEq α] in
lemma mem_good {p : α → β} {X : Finset (Finset α)} {s : Finset β} :
    s ∈ good p X ↔ ∀ j ∈ X, j.Nonempty → j.card < 2 * (picked p s j).card := by
  classical
  simp [good]

omit [DecidableEq α] in
lemma upper_good (p : α → β) (X : Finset (Finset α)) :
    IsUpperSet (good p X : Set (Finset β)) := by
  intro s t h hs
  refine mem_good.mpr ?_
  intro j hj hn
  exact lt_of_lt_of_le (mem_good.mp hs j hj hn)
    (Nat.mul_le_mul_left _ (card_le_card (picked_mono p h j)))

lemma advance (p : α → β) (j : Finset α) {z : α} (hz : z ∈ j) {s : Finset β}
    (hs : p z ∉ s) (weak : j.card ≤ 2 * (picked p s j).card) :
    insert (p z) s ∈ good p {j} := by
  have sub : insert z (picked p s j) ⊆ picked p (insert (p z) s) j := by
    apply insert_subset
    · exact mem_filter.mpr ⟨hz, mem_insert_self _ _⟩
    · exact picked_mono p (subset_insert _ _) _
  have hz' : z ∉ picked p s j := fun h => hs (mem_filter.mp h).2
  have hc := card_le_card sub
  rw [card_insert_of_notMem hz'] at hc
  apply mem_good.mpr
  intro i hi _
  rw [mem_singleton.mp hi]
  omega

/-- At least one of a mask and its complement covers half the label.
In case of a tie, add one prescribed missing cell. -/
lemma quarter (p : α → β) (j : Finset α) :
    2 ^ Fintype.card β ≤ 4 * (good p {j}).card := by
  classical
  by_cases hj : j.Nonempty
  · obtain ⟨z, hz⟩ := hj
    let G := good p {j}
    let A := G ∪ G.image (fun s => s.erase (p z))
    have hA : A.card ≤ G.card + G.card :=
      (card_union_le ..).trans (Nat.add_le_add_left card_image_le _)
    have hsub : (univ : Finset (Finset β)) ⊆ A ∪ A.image (fun s => sᶜ) := by
      intro s _
      have part : (picked p s j).card + (picked p sᶜ j).card = j.card := by
        simpa [picked] using j.card_filter_add_card_filter_not (fun a => p a ∈ s)
      have includeGood (t : Finset β) (h : j.card < 2 * (picked p t j).card) : t ∈ A := by
        apply mem_union.mpr
        left
        refine mem_good.mpr ?_
        simpa using (fun _ : j.Nonempty => h)
      have includeTie (t : Finset β) (ht : p z ∉ t)
          (h : j.card ≤ 2 * (picked p t j).card) : t ∈ A :=
        mem_union.mpr (Or.inr (mem_image.mpr
          ⟨insert (p z) t, advance p j hz ht h, erase_insert ht⟩))
      rw [mem_union]
      by_cases h : j.card < 2 * (picked p s j).card
      · exact Or.inl (includeGood s h)
      by_cases h' : j.card < 2 * (picked p sᶜ j).card
      · exact Or.inr (mem_image.mpr ⟨sᶜ, includeGood _ h', compl_compl _⟩)
      by_cases hzs : p z ∈ s
      · exact Or.inr (mem_image.mpr ⟨sᶜ, includeTie _ (by simp [hzs]) (by omega),
            compl_compl _⟩)
      · exact Or.inl (includeTie s hzs (by omega))
    have le : (univ : Finset (Finset β)).card ≤ A.card + A.card :=
      (card_le_card hsub).trans ((card_union_le ..).trans
        (Nat.add_le_add_left card_image_le _))
    rw [card_univ, Fintype.card_finset] at le
    change _ ≤ 4 * G.card
    omega
  · have all : good p {j} = univ := by
      ext s
      simp [mem_good, hj]
    rw [all, card_univ, Fintype.card_finset]
    omega

lemma count_good (p : α → β) (X : Finset (Finset α)) :
    2 ^ Fintype.card β ≤ 4 ^ X.card * (good p X).card := by
  induction X using Finset.induction with
  | empty =>
    have all : good p ∅ = univ := by ext s; simp [mem_good]
    simp [all, Fintype.card_finset]
  | @insert j X hj ih =>
    have eq : good p (insert j X) = good p {j} ∩ good p X := by
      ext s
      simp [mem_good]
    rw [eq, card_insert_of_notMem hj, pow_succ']
    let U := 2 ^ Fintype.card β
    have pos : 0 < U := Nat.pow_pos (by decide)
    apply Nat.le_of_mul_le_mul_left _ pos
    calc
      U * U ≤ (4 * (good p {j}).card) * (4 ^ X.card * (good p X).card) :=
        Nat.mul_le_mul (quarter p j) ih
      _ = (4 * 4 ^ X.card) * ((good p {j}).card * (good p X).card) := by ring
      _ ≤ (4 * 4 ^ X.card) * (U * (good p {j} ∩ good p X).card) :=
        Nat.mul_le_mul_left _ ((upper_good p {j}).le_card_inter_finset (upper_good p X))
      _ = _ := by ring

omit [Fintype β] in
/-- Weighting cell masks by two to their size gives a factor of three per cell. -/
lemma weighted_masks (s : Finset β) :
    ∑ u ∈ s.powerset, (2 : ℕ)^u.card = 3^s.card := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [sum_powerset_insert ha, card_insert_of_notMem ha, ih]
    have part : (∑ u ∈ s.powerset, (2 : ℕ)^(insert a u).card)
        = (∑ u ∈ s.powerset, (2 : ℕ)^u.card) * 2 := by
      rw [sum_mul]
      refine sum_congr rfl ?_
      intro u hu
      rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hu) ha), pow_succ]
    rw [part, ih, pow_succ]
    omega

lemma tail_bound (F : Finset (Finset β)) (m : ℕ) (hall : ∀ s ∈ F, m ≤ s.card) :
    F.card * 2^m ≤ 3^(Fintype.card β) := by
  have hs : F ⊆ (univ : Finset β).powerset := fun s _ => mem_powerset.mpr (subset_univ s)
  calc
    _ = ∑ _s ∈ F, 2^m := by rw [sum_const, nsmul_eq_mul]; simp
    _ ≤ ∑ s ∈ F, 2^s.card :=
      sum_le_sum fun s hs' => Nat.pow_le_pow_right (by decide) (hall s hs')
    _ ≤ ∑ s ∈ (univ : Finset β).powerset, 2^s.card := sum_le_sum_of_subset hs
    _ = _ := by rw [weighted_masks, card_univ]

/-- A fraction of at least 4^(-u) works for all labels, whereas fewer
than this many masks use at least 21u cells out of 32u. -/
lemma small_mask (p : α → β) (X : Finset (Finset α)) {u : ℕ}
    (hu : 0 < u) (hx : X.card ≤ u) (size : Fintype.card β = 32*u) :
    ∃ s ∈ good p X, s.card < 21*u := by
  by_contra bad
  have hall : ∀ s ∈ good p X, 21*u ≤ s.card :=
    fun s hs => le_of_not_gt fun h => bad ⟨s, hs, h⟩
  have low := count_good p X
  have high := tail_bound _ _ hall
  rw [size] at low high
  have lo : (2^32 * 2^21)^u ≤ (4 * 3^32)^u := by
    rw [Nat.mul_pow, Nat.mul_pow 4, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul 3]
    calc
      _ ≤ (4^u * (good p X).card) * 2^(21*u) :=
        Nat.mul_le_mul_right _ (low.trans (Nat.mul_le_mul_right _
          (Nat.pow_le_pow_right (by decide) hx)))
      _ ≤ _ := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ high
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_left (a := 4 * 3^32)
    (b := 2^32 * 2^21) (by decide) hu.ne') lo

lemma slack (b : ℕ) (hb : 10 ≤ b) : 21*b ≤ 2^b := by
  induction b, hb using Nat.le_induction with
  | base => decide
  | succ i hi ih => rw [pow_succ]; omega

/-- Group the 3k+1 coordinates into 32u cells, each of size at most t.
Choose one completion for each small mask before seeing the requests. -/
theorem exact_list (u : ℕ) (hu : 0 < u) (k : ℕ) (hk : 2^(32*u) ≤ k) :
    ∃ V : Finset (Finset (Fin (3*k+1))), V.card ≤ k ∧
      (∀ v ∈ V, v.card = 2*k) ∧
      ∀ X : Finset (Finset (Fin (3*k+1))), X.card ≤ u →
        ∃ v ∈ V, ∀ j ∈ X, j.Nonempty → j.card < 2 * (v ∩ j).card := by
  classical
  let b := 32*u
  let t := 3*k/b + 1
  have bp : 10 ≤ b := by unfold b; omega
  have size : 3*k+1 ≤ b*t := Nat.lt_mul_div_succ _ (by omega)
  have room : 21*u*t ≤ 2*k := by
    have sk : 21*b ≤ k := (slack b bp).trans hk
    have bt : b*t ≤ 3*k+b := by
      unfold t
      rw [mul_add, mul_one]
      exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
    unfold b at sk bt
    rw [mul_assoc] at bt ⊢
    omega
  obtain ⟨e⟩ : Nonempty (Fin (3*k+1) ↪ Fin b × Fin t) :=
    Function.Embedding.nonempty_of_card_le (by
      simpa only [Fintype.card_prod, Fintype.card_fin] using size)
  let p := fun x => (e x).1
  let A := (univ : Finset (Finset (Fin b))).filter (fun s => s.card < 21*u)
  have fill (s : Finset (Fin b)) (hs : s ∈ A) :
      ∃ v : Finset (Fin (3*k+1)), picked p s univ ⊆ v ∧ v.card = 2*k := by
    have hcard : (picked p s univ).card ≤ (s ×ˢ (univ : Finset (Fin t))).card := by
      apply card_le_card_of_injOn e _ e.injective.injOn
      exact fun a ha => mem_product.mpr ⟨(mem_filter.mp ha).2, mem_univ _⟩
    rw [card_product, card_univ, Fintype.card_fin] at hcard
    apply exists_superset_card_eq
    · exact hcard.trans ((Nat.mul_le_mul_right t (mem_filter.mp hs).2.le).trans room)
    · rw [Fintype.card_fin]
      omega
  let f : Finset (Fin b) → Finset (Fin (3*k+1)) :=
    fun s => if hs : s ∈ A then (fill s hs).choose else ∅
  have spec (s : Finset (Fin b)) (hs : s ∈ A) :
      picked p s univ ⊆ f s ∧ (f s).card = 2*k := by
    simpa only [f, dif_pos hs] using (fill s hs).choose_spec
  refine ⟨A.image f, ?_, ?_, ?_⟩
  · apply card_image_le.trans
    have le := A.card_le_univ
    rw [Fintype.card_finset, Fintype.card_fin] at le
    exact le.trans hk
  · intro v hv
    obtain ⟨s, hs, rfl⟩ := mem_image.mp hv
    exact (spec s hs).2
  · intro X hx
    obtain ⟨s, hs, hsmall⟩ := small_mask p X hu hx (Fintype.card_fin b)
    have ha : s ∈ A := mem_filter.mpr ⟨mem_univ _, hsmall⟩
    refine ⟨f s, mem_image_of_mem f ha, ?_⟩
    intro j hj hn
    apply lt_of_lt_of_le (mem_good.mp hs j hj hn)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro z hz
    obtain ⟨hzj, he⟩ := mem_filter.mp hz
    exact mem_inter.mpr ⟨(spec s ha).1 (mem_filter.mpr ⟨mem_univ _, he⟩), hzj⟩

end Majority

/-- One finite list simultaneously works for all requests of size at most 2h. -/
theorem majority_list (h : ℕ) :
    ∃ k : ℕ, h < k ∧ 2 ≤ k ∧
    ∃ V : Finset (Finset (Fin (3*k+1))), V.card ≤ k ∧
      (∀ v ∈ V, v.card = 2*k) ∧
      ∀ X : Finset (Finset (Fin (3*k+1))), X.card ≤ 2*h →
        ∃ v ∈ V, ∀ j ∈ X, j.Nonempty → j.card < 2 * (v ∩ j).card := by
  let k := 2^(32 * (2*h+1))
  have big : 32 * (2*h+1) < k := Nat.lt_two_pow_self
  obtain ⟨V, hc, hw, hx⟩ := Majority.exact_list (2*h+1) (by omega) k le_rfl
  exact ⟨k, by omega, by omega, V, hc, hw, fun X hX => hx X (by omega)⟩

end Price58
