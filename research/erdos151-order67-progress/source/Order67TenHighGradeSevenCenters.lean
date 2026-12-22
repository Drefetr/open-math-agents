import Order67TenHighGradeSevenFibers
import Order67TenHighGradeSevenRetention

/-! A missing-slot contradiction at an eight-set close to a grade-seven center. -/
namespace Erdos151.Order67

open Finset SimpleGraph AtMostFiveHigh

open Classical in
theorem induced_eight_five_center_contacts_impossible_of_complete_slots
    {G : SimpleGraph (Fin 67)} {J K W : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hDegree : ∀ v ∈ J, G.degree v ≤ 13)
    (hJ : G.IsIndepSet J) (hJK : J ⊆ K) (hJ8 : J.card = 8)
    (hMax : ∀ I ⊆ K, G.IsIndepSet I → I.card ≤ 8)
    (huW : u ∉ W) (hK : K = univ \ insert u W)
    (hU : 5 ≤ ordinaryContacts G J u)
    (hMeet : ∀ v ∈ W, 0 < ordinaryContacts G J v)
    (hW : ∀ a ∈ J, G.IsClique (fiber G J W a : Set (Fin 67)))
    (hCross : ∀ a ∈ J, ∀ x ∈ fiber G J (K \ J) a, ∀ y ∈ fiber G J W a, G.Adj x y) :
    False := by
  have hNo : ¬ enlargesIn G J K := by
    rintro ⟨I, hIK, hI, hSize, _⟩
    have := hMax I hIK hI
    omega
  obtain ⟨_, hFib⟩ := induced_local_of_no_enlargement hJ hJK hNo
  have hDisjoint : Disjoint (K \ J) W := disjoint_left.mpr fun x hx hW => by
    have hxK := (mem_sdiff.mp hx).1
    rw [hK] at hxK
    exact (mem_sdiff.mp hxK).2 (mem_insert_of_mem hW)
  have hSlots := private_slot_cap_of_complete_crossings hG hDisjoint hFib hW hCross
  rw [hJ8] at hSlots
  have hLdg := induced_maximum_private_contact_ledger hJ hJK
    (fun I hIK hI => (hMax I hIK hI).trans_eq hJ8.symm) hDegree
  have hOmit : univ \ K = insert u W := by simp [hK]
  rw [hOmit, sum_insert huW, hJ8] at hLdg
  have hDemand := sum_le_sum (s := W) (f := fun _ => 2)
    (g := fun v => ordinaryContacts G J v + if ordinaryContacts G J v = 1 then 1 else 0)
    (fun v hv => by have := hMeet v hv; split <;> omega)
  rw [sum_const, smul_eq_mul, sum_add_distrib, ← sum_filter] at hDemand
  simp only [sum_const, smul_eq_mul, mul_one] at hDemand
  change W.card * 2 ≤ (∑ v ∈ W, ordinaryContacts G J v) + (oneContact G J W).card
    at hDemand
  have hCounts : K.card + W.card = 66 := by
    have hPart := card_sdiff_add_card_inter (univ : Finset (Fin 67)) (insert u W)
    rw [← hK, univ_inter, card_insert_of_notMem huW, card_univ, Fintype.card_fin] at hPart
    omega
  have hK8 := (card_le_card hJK)
  omega

#print axioms induced_eight_five_center_contacts_impossible_of_complete_slots

end Erdos151.Order67
