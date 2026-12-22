import Order67ThirteenHighTwelveNoEightAGradeTenSevenToNine

/-! Three P highs are impossible when there are ten A highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_nine_a_three_grade_tens_have_edge
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r s v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA9 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 9)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10)
    (hsH : s ∈ H) (hs10 : bareDegree G s = 10)
    (hpr : p ≠ r) (hps : p ≠ s) (hrs : r ≠ s)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : Bare G p r ∨ Bare G p s ∨ Bare G r s := by
  by_contra hNone
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let K : Finset (Fin 67) := {p,r,s}
  let F := sixLeafAllTBareGraph G K
  have hK3 : K.card = 3 := by simp [K, hpr, hps, hrs]
  have hAsub : A ⊆ H := filter_subset _ _
  have hOut4 : (H \ A).card = 4 := by
    rw [card_sdiff_of_subset hAsub, hH]
    change A.card = 9 at hA9
    omega
  have hKsub : K ⊆ H \ A := by
    intro x hx
    simp only [K, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    . exact mem_sdiff.mpr ⟨hpH, by intro h; have := (mem_filter.mp h).2.1; omega⟩
    . exact mem_sdiff.mpr ⟨hrH, by intro h; have := (mem_filter.mp h).2.1; omega⟩
    . exact mem_sdiff.mpr ⟨hsH, by intro h; have := (mem_filter.mp h).2.1; omega⟩
  have hRest : ((H \ A) \ K).card = 1 := by
    rw [card_sdiff_of_subset hKsub, hOut4, hK3]
  obtain ⟨q, hqRest⟩ := card_pos.mp (by omega : 0 < ((H \ A) \ K).card)
  have hqO := (mem_sdiff.mp hqRest).1
  have hqK := (mem_sdiff.mp hqRest).2
  have hOut : H \ A = insert q K := by
    apply eq_of_subset_of_card_le
    . intro x hx
      by_cases hxK : x ∈ K
      . exact mem_insert_of_mem hxK
      . have hxRest : x ∈ (H \ A) \ K := mem_sdiff.mpr ⟨hx, hxK⟩
        have he : x = q := (card_le_one.mp (by omega : ((H \ A) \ K).card ≤ 1)) x hxRest q hqRest
        exact mem_insert.mpr (Or.inl he)
    . rw [card_insert_of_notMem hqK, hK3, hOut4]
  have hKH : K ⊆ H := hKsub.trans sdiff_subset
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hNoK : ∀ t ∈ K, ∀ u ∈ K, ¬ Bare G t u := by
    intro t ht u hu htu
    simp only [K, mem_insert, mem_singleton] at ht hu
    rcases ht with rfl | rfl | rfl <;> rcases hu with rfl | rfl | rfl
    all_goals first | exact htu.1.ne rfl | exact hNone (Or.inl htu) | exact hNone (Or.inr (Or.inl htu)) | exact hNone (Or.inr (Or.inr htu)) | exact hNone (Or.inl (hSym _ _ htu)) | exact hNone (Or.inr (Or.inl (hSym _ _ htu))) | exact hNone (Or.inr (Or.inr (hSym _ _ htu)))
  have hExtOne : ∀ t ∈ K, bareContacts G (H \ A) t ≤ 1 := by
    intro t ht
    rw [hOut]
    have hSub : (insert q K).filter (Bare G t) ⊆ {q} := by
      intro u hu
      have hu' := (mem_filter.mp hu).1
      have htu := (mem_filter.mp hu).2
      rcases mem_insert.mp hu' with he | huK
      . exact mem_singleton.mpr he
      . exact False.elim (hNoK t ht u huK htu)
    have hc := card_le_card hSub
    simpa [bareContacts] using hc
  have hEachFive : ∀ t ∈ K, bareContacts G H t = 5 := by
    intro t ht
    simp only [K, mem_insert, mem_singleton] at ht
    have htH : t ∈ H := hKH (by simpa [K] using ht)
    have ht10 : bareDegree G t = 10 := by rcases ht with rfl | rfl | rfl <;> assumption
    have ht5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes htH ht10 hvH hv9 hv7).2
    have hc := (bare_row_cut (G := G) (H := H) t).1
    have he : bareContacts G H t = (bareRow G t ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext x; simp only [mem_filter, mem_inter, mem_univ, true_and]; tauto
    omega
  have hTotal : (∑ t ∈ K, bareContacts G H t) = 15 := by
    rw [sum_congr rfl hEachFive, sum_const, smul_eq_mul, hK3]
  have hPartition : ∀ t, bareContacts G A t + bareContacts G (H \ A) t = bareContacts G H t := by
    intro t
    have h := bareContacts_partition (G := G) (I := H) (H := A) t
    rw [inter_eq_right.mpr hAsub] at h
    omega
  have hExtSum := sum_le_sum hExtOne
  rw [sum_const, smul_eq_mul, hK3] at hExtSum
  have hSumPart : (∑ t ∈ K, bareContacts G A t) + (∑ t ∈ K, bareContacts G (H \ A) t) = 15 := by
    rw [← sum_add_distrib, sum_congr rfl (fun t _ => hPartition t), hTotal]
  have hAContact : ∀ x ∈ A, bareContacts G K x ≤ 1 := by
    intro x hxA
    apply card_le_one.mpr
    intro t ht u hu
    have htK := (mem_filter.mp ht).1
    have huK := (mem_filter.mp hu).1
    have hxt := (mem_filter.mp ht).2
    have hxu := (mem_filter.mp hu).2
    by_contra htu
    have htH := hKH htK
    have huH := hKH huK
    have ht10 : bareDegree G t = 10 := by
      simp only [K, mem_insert, mem_singleton] at htK
      rcases htK with rfl | rfl | rfl <;> assumption
    have hu10 : bareDegree G u = 10 := by
      simp only [K, mem_insert, mem_singleton] at huK
      rcases huK with rfl | rfl | rfl <;> assumption
    have hxType := (mem_filter.mp hxA).2
    exact rank_twelve_no_eight_a_no_two_grade_ten_neighbors c hH hAlpha hSpokes htH ht10 huH hu10 htu
      (mem_filter.mp hxA).1 hxType.1 hxType.2 hxt hxu
  have hUpper := sum_le_sum hAContact
  rw [sum_const, smul_eq_mul, mul_one] at hUpper
  have hCross := sum_bareContacts_comm (G := G) K A
  change A.card = 9 at hA9
  omega

#print axioms rank_twelve_no_eight_nine_a_three_grade_tens_have_edge
end Erdos151.Order67
