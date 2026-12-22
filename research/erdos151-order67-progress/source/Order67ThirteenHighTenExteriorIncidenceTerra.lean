import Order67ThirteenHighTenEightExcessProbe

/-! Actual bare cross-incidence between an eight-row and its five-high exterior. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem eight_exterior_selected_incidence {G : SimpleGraph (Fin 67)}
    {H P K : Finset (Fin 67)} {x w : Fin 67}
    (hP : P = H.filter (Bare G x)) (hPc : P.card=8)
    (hInd : G.IsIndepSet (↑P : Set (Fin 67)))
    (hx : x∈K) (hw : w∉K) (hA : H \ P=insert w K) :
    (∑ q ∈ P, bareContacts G H q) = 8+bareContacts G P w+
      ∑ z ∈ K.erase x, bareContacts G P z := by
  let A := H \ P
  have hRow (q : Fin 67) (hq : q∈P) : bareContacts G H q=bareContacts G A q := by
    change (H.filter (Bare G q)).card=(A.filter (Bare G q)).card
    congr 1
    ext z
    simp only [mem_filter, A, mem_sdiff]
    constructor
    · rintro ⟨hzH,hzB⟩
      exact ⟨⟨hzH,fun hzP => hInd hq hzP hzB.1.ne hzB.1⟩,hzB⟩
    · rintro ⟨⟨hzH,_⟩,hzB⟩
      exact ⟨hzH,hzB⟩
  have hSwap : (∑ q ∈ P,bareContacts G H q) = ∑ z ∈ A,bareContacts G P z := by
    rw [sum_congr rfl hRow, sum_bareContacts_comm]
  have hwP : w∉P := by
    have hwA : w∈H \ P := by rw [hA]; exact mem_insert_self _ _
    exact (mem_sdiff.mp hwA).2
  have hroot : bareContacts G P x=8 := by
    change (P.filter (Bare G x)).card=8
    rw [filter_eq_self.mpr (fun z hz => (mem_filter.mp (hP ▸ hz)).2),hPc]
  have hErase : (∑ z ∈ K,bareContacts G P z) = bareContacts G P x +
      ∑ z ∈ K.erase x,bareContacts G P z := by
    have hh := sum_erase_add K (bareContacts G P) hx
    omega
  rw [hSwap]
  change (∑ z ∈ H \ P,bareContacts G P z) = _
  rw [hA,sum_insert hw,hErase,hroot]
  omega

#print axioms eight_exterior_selected_incidence
end Erdos151.Order67.RankTenJoint
