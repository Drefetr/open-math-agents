import Order67ThirteenHighTwelveRegularSupportCount

/-! A spanning two-regular crossing bounds independence even if either side has additional edges. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open scoped Classical

theorem independent_width_of_two_regular_crossing {G : SimpleGraph (Fin 67)}
    {U S V : Finset (Fin 67)} (hVU : V ⊆ U) (hI : G.IsIndepSet V)
    (hLeft : ∀ j ∈ S, bareContacts G (U \ S) j = 2)
    (hRight : ∀ j ∈ U \ S, bareContacts G S j = 2) : V.card ≤ (U \ S).card := by
  let R := U \ S
  let A := V ∩ S
  let B := R \ V
  have hTwo (j : Fin 67) (hj : j ∈ A) : bareContacts G B j = 2 := by
    have he : B.filter (Bare G j) = R.filter (Bare G j) := by
      apply Subset.antisymm (filter_subset_filter _ sdiff_subset)
      intro k hk
      obtain ⟨hkR,hb⟩ := mem_filter.mp hk
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hkR,fun hkV => hI (mem_inter.mp hj).1 hkV hb.1.ne hb.1⟩,hb⟩
    exact (congrArg card he).trans (hLeft j (mem_inter.mp hj).2)
  have hBound (j : Fin 67) (hj : j ∈ B) : bareContacts G A j ≤ 2 :=
    (card_le_card (filter_subset_filter (Bare G j) (inter_subset_right : A ⊆ S))).trans_eq
      (hRight j (mem_sdiff.mp hj).1)
  have hh := sum_le_sum hBound
  rw [sum_bareContacts_comm (G := G) B A,sum_congr rfl hTwo,sum_const,sum_const,smul_eq_mul,smul_eq_mul] at hh
  have hEq : V \ S = V ∩ R := by
    ext j
    exact ⟨fun h => mem_inter.mpr ⟨(mem_sdiff.mp h).1,mem_sdiff.mpr ⟨hVU (mem_sdiff.mp h).1,(mem_sdiff.mp h).2⟩⟩,
      fun h => mem_sdiff.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).2⟩⟩
  have hv := card_sdiff_add_card_inter V S
  rw [hEq] at hv
  change (V ∩ R).card+A.card=V.card at hv
  have hr := card_sdiff_add_card_inter R V
  rw [inter_comm R V] at hr
  change B.card+(V ∩ R).card=R.card at hr
  change V.card ≤ R.card
  omega

#print axioms independent_width_of_two_regular_crossing
end Erdos151.Order67.AfterIsolation
