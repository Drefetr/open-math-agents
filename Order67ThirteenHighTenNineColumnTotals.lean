import Order67ThirteenHighTenNineTwoContactColumn
import Order67ThirteenHighTenNineScoreTable

/-! Three physical high columns control the pivot excess, total high incidences and grade ceiling. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open scoped Classical

theorem nine_high_column_totals {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 10)
    (hHigh : ∀ z ∈ H, 6 ≤ bareDegree G z) (hx10 : bareDegree G x = 10) (hx9 : bareContacts G H x = 9)
    (hX : G.IsIndepSet ((H \ H.filter (Bare G x) : Finset (Fin 67)) : Set (Fin 67))) :
    let P := H.filter (Bare G x)
    let Q := H \ insert x P
    ∃ d f g : Nat, d ≤ 9 ∧ f ≤ 9 ∧ g ≤ 9 ∧
      (∑ i ∈ P,bareContacts G H i) = 9+d+f+g ∧
      bareHighExcess G H (bareRow G x) = 7+(d-2)+(f-2)+(g-2) ∧
      (∑ j ∈ Q,bareDegree G j) ≤ nineColumnCeiling d + nineColumnCeiling f + nineColumnCeiling g := by
  intro P Q
  let c := bareContacts G P
  obtain ⟨hxH,hPc,_,hPJ,_,hI,_,_,_,_,_⟩ := next_high_contact_root_row_profile ctx hH ha hHigh hx10 hx9
  change P = bareRow G x ∩ H at hPJ
  change P.card = 9 at hPc
  have hPH : P ⊆ H := filter_subset _ _
  have hPI : G.IsIndepSet P := hI.mono (coe_subset.mpr (hPJ ▸ inter_subset_left : P ⊆ bareRow G x))
  have hxP : x ∉ P := fun h => (mem_filter.mp h).2.1.ne rfl
  have hxQ : x ∉ Q := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
  have hQc : Q.card = 3 := by
    change (H \ insert x P).card = 3
    rw [card_sdiff_of_subset (insert_subset hxH hPH),card_insert_of_notMem hxP,hH,hPc]
  have hRest : H \ P = insert x Q := by
    ext j
    by_cases hj : j = x
    · subst j; simp [hxH,hxP]
    · simp [Q,hj]
  have hOut : H \ bareRow G x = H \ P := by rw [hPJ]; ext j; simp
  have hxC : c x = 9 := by
    change (P.filter (Bare G x)).card = 9
    rw [filter_eq_self.mpr (fun j hj => (mem_filter.mp hj).2),hPc]
  have hEm (j : Fin 67) (hj : j ∈ P) : c j = 0 := card_eq_zero.mpr
    (eq_empty_iff_forall_notMem.mpr (fun z hz => hPI hj (mem_filter.mp hz).1 (mem_filter.mp hz).2.1.ne (mem_filter.mp hz).2.1))
  have hCount := sum_sdiff (f := c) hPH
  rw [sum_eq_zero hEm,add_zero,hRest,sum_insert hxQ,hxC] at hCount
  change 9 + (∑ i ∈ Q,c i) = ∑ i ∈ H,bareContacts G P i at hCount
  rw [sum_bareContacts_comm (G := G) H P] at hCount
  have hE : bareHighExcess G H (bareRow G x) = 7 + ∑ j ∈ Q,(c j-2) := by
    change (∑ i ∈ H \ bareRow G x, (bareContacts G (bareRow G x ∩ H) i-2)) = _
    rw [← hPJ,hOut,hRest,sum_insert hxQ]
    change c x-2+_ = _
    rw [hxC]
  have hC9 (z : Fin 67) : c z ≤ 9 := (card_le_card (filter_subset _ P)).trans_eq hPc
  have hEach (z : Fin 67) (hz : z ∈ Q) : bareDegree G z ≤ nineColumnCeiling (c z) := by
    have hzH := (mem_sdiff.mp hz).1
    have hzR : z ∈ H \ P := mem_sdiff.mpr ⟨hzH,fun hp => (mem_sdiff.mp hz).2 (mem_insert_of_mem hp)⟩
    have he : bareContacts G H z = c z := by
      apply congrArg card
      apply Subset.antisymm _ (filter_subset_filter _ hPH)
      intro j hj
      have hb := (mem_filter.mp hj).2
      refine mem_filter.mpr ⟨?_,hb⟩
      by_contra hp
      exact hX hzR (mem_sdiff.mpr ⟨(mem_filter.mp hj).1,hp⟩) hb.1.ne hb.1
    obtain ⟨_,hb,hSmall,_,_⟩ := initial_high_caps ctx hH ha hzH
    rw [he] at hb hSmall
    unfold nineColumnCeiling
    split
    · exact hb.trans (min_le_left _ _)
    · split
      next h2 => exact nine_neighbours_two_contact_column_grade ctx hH ha hHigh hx10 hx9 hX hz (he.trans h2)
      next => exact le_min (hSmall (by omega)) (by omega)
  obtain ⟨i,j,k,hij,hik,hjk,hEq⟩ := card_eq_three.mp hQc
  have hSum (v : Fin 67 → Nat) : (∑ z ∈ Q,v z) = v i + v j + v k := by
    rw [hEq]
    simp [hij,hik,hjk,Nat.add_assoc]
  have hCeil := sum_le_sum hEach
  rw [hSum,hSum] at hCeil
  rw [hSum] at hCount hE
  exact ⟨_,_,_,hC9 i,hC9 j,hC9 k,by omega,by omega,(hSum (bareDegree G)).le.trans hCeil⟩

#print axioms nine_high_column_totals
end Erdos151.Order67.RankTenJoint
