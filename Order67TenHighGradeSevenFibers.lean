import Order67TenHighNineLedger

/-! Ordinary private-fiber bounds for the rank-nine, ten-high deletion arguments. -/
namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
theorem private_slot_cap_of_complete_crossings
    {G : SimpleGraph (Fin 67)} {J P W : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hDisjoint : Disjoint P W)
    (hPrivate : ∀ a ∈ J, G.IsClique (fiber G J P a : Set (Fin 67)))
    (hHolders : ∀ a ∈ J, G.IsClique (fiber G J W a : Set (Fin 67)))
    (hCross : ∀ a ∈ J, ∀ x ∈ fiber G J P a, ∀ y ∈ fiber G J W a, G.Adj x y) :
    (oneContact G J P).card + (oneContact G J W).card ≤ 2 * J.card := by
  have hCombined (a : Fin 67) (ha : a ∈ J) :
      G.IsClique (fiber G J (P ∪ W) a : Set (Fin 67)) := by
    have hEq : fiber G J (P ∪ W) a = fiber G J P a ∪ fiber G J W a := by
      simp only [fiber, filter_union]
    intro x hx y hy hxy
    change x ∈ fiber G J (P ∪ W) a at hx
    change y ∈ fiber G J (P ∪ W) a at hy
    rw [hEq] at hx hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hPrivate a ha hx hy hxy
    · exact hCross a ha x hx y hy
    · exact (hCross a ha y hy x hx).symm
    · exact hHolders a ha hx hy hxy
  have hCap := sum_le_sum (s := J) fun a ha => fiber_card_le_two hG (hCombined a ha)
  have hUnion : oneContact G J (P ∪ W) = oneContact G J P ∪ oneContact G J W := by
    simp only [oneContact, filter_union]
  have hOneDisj : Disjoint (oneContact G J P) (oneContact G J W) :=
    hDisjoint.mono (filter_subset _ _) (filter_subset _ _)
  rw [sum_fiber_sizes, hUnion, card_union_of_disjoint hOneDisj, sum_const, smul_eq_mul] at hCap
  omega

open Classical in
/-- Keep the exact ordinary excess when charging outside contacts at a maximum induced set. -/
theorem induced_maximum_private_contact_ledger
    {G : SimpleGraph (Fin 67)} {J K : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K)
    (hMax : ∀ I ⊆ K, G.IsIndepSet I → I.card ≤ J.card)
    (hDegree : ∀ v ∈ J, G.degree v ≤ 13) :
    2 * (K.card - J.card) + (∑ v ∈ univ \ K, ordinaryContacts G J v) +
      (∑ v ∈ K \ J, (ordinaryContacts G J v - 2)) ≤
        13 * J.card + (oneContact G J (K \ J)).card := by
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨I, hIK, hI, hSize, _⟩
    have := hMax I hIK hI
    omega
  obtain ⟨hDom, _⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hRow (v : Fin 67) (hv : v ∈ K \ J) :
      2 + (ordinaryContacts G J v - 2) =
        ordinaryContacts G J v + if ordinaryContacts G J v = 1 then 1 else 0 := by
    have := hDom v hv
    split <;> omega
  have hRows := sum_congr rfl hRow
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter,
    card_sdiff_of_subset hJK] at hRows
  have hCross : (∑ v ∈ K \ J, ordinaryContacts G J v) =
      ∑ v ∈ J, ordinaryContacts G K v := by
    rw [sum_ordinary_contacts_comm (K \ J) J]
    apply sum_congr rfl
    intro v hv
    have hEq : (K \ J).filter (G.Adj v) = K.filter (G.Adj v) := by
      ext w
      simp only [mem_filter, mem_sdiff]
      constructor
      · rintro ⟨⟨hwK, _⟩, hvw⟩
        exact ⟨hwK, hvw⟩
      · rintro ⟨hwK, hvw⟩
        exact ⟨⟨hwK, fun hwJ => hJ hv hwJ hvw.ne hvw⟩, hvw⟩
    simp [ordinaryContacts, hEq]
  rw [hCross] at hRows
  have hCap := sum_le_sum (s := J) hDegree
  rw [sum_const, smul_eq_mul] at hCap
  have hSplit (v : Fin 67) (_ : v ∈ J) :
      ordinaryContacts G K v + ordinaryContacts G (univ \ K) v = G.degree v := by
    simpa [Nat.add_comm] using ordinary_degree_high_low_partition G K v
  have hSum := sum_congr rfl hSplit
  rw [sum_add_distrib, sum_ordinary_contacts_comm J (univ \ K)] at hSum
  simp only [sum_const, smul_eq_mul, mul_one] at hRows
  change _ + _ = _ + (oneContact G J (K \ J)).card at hRows
  omega

#print axioms private_slot_cap_of_complete_crossings
#print axioms induced_maximum_private_contact_ledger

end Erdos151.Order67
