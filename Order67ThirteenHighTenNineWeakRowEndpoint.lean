import Order67ThirteenHighTenNineTwoContactColumn
import Order67ThirteenHighTwelvePositiveActualRow

/-! An enlarged nine-neighbour probe at a two-contact spoke must pay for the whole complementary high set. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

theorem nine_neighbours_two_contact_extra_payment {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x y : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 10) (hxH : x ∈ H)
    (hx10 : bareDegree G x = 10) (hx9 : bareContacts G H x = 9) (hy : Bare G x y) (hyH : y ∈ H)
    (hb : 6 ≤ bareDegree G y) (hy2 : bareContacts G H y = 2)
    {T : Finset (Fin 67)} (hi : G.IsIndepSet T) (hT : T ⊆ nonbareOrdinary G y ∩ lows H)
    (hLarge : 9 ≤ bareDegree G y + T.card) :
    let P := H.filter (Bare G x)
    let Q := H \ insert x P
    20 + bareDegree G y + (∑ j ∈ P, (bareContacts G H j-2)) ≤ ∑ j ∈ Q, bareDegree G j := by
  intro P Q
  let I := bareRow G y ∪ T
  let A := bareRow G y ∩ H
  have hNB := hT.trans inter_subset_left
  obtain ⟨hInd,hDis⟩ := TwelveHighEleven.bare_row_union_nonbare_independent hi hNB
  have hThin := thin_nonbare_low_extra_budget ctx ha hb (hy2.le.trans (by decide)) hi hT
  have hn : I.card = 9 := by
    change (bareRow G y ∪ T).card = 9
    rw [card_union_of_disjoint hDis,TwelveHighUpper.bare_row_card]
    omega
  have hIH : I ∩ H = A := by
    ext z
    simp only [I,A,mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1.elim id (fun ht => False.elim ((mem_sdiff.mp (mem_inter.mp (hT ht)).2).2 h.2)),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  have hAdj (z : Fin 67) (hz : z ∈ I) : G.Adj y z := by
    rcases mem_union.mp hz with h|h
    · exact (mem_filter.mp h).2.1
    · exact (G.mem_neighborFinset y z).mp (mem_filter.mp (hNB h)).1
  obtain ⟨e,ho,hN,hF,_,_,_,hPay⟩ := RankTwelveMask.actual_root_row ctx (ha.le.trans (by decide)) hyH
    (by omega : 7 ≤ I.card) hInd hAdj subset_union_left hIH
  let S := e.J ∩ H
  let O := (H \ e.J).erase y
  let d := bareContacts G S
  let r := bareDegree G y - e.steps - d y
  change e.floor + (d y+r-2) + (∑ j ∈ O,(d j-2)) + _ + e.lowExcess ≤ e.raw at hPay
  have hKeep : bareDegree G y ≤ d y+r+e.steps := by dsimp [r]; omega
  have hEnd := e.independent.card_le_indepNum.trans_eq ha
  have hAc : A.card = 2 := (ManyHigh.bare_row_cut (G := G) (H := H) y).2.trans hy2
  have hW := e.high_growth
  rw [hIH,hAc] at hW
  change S.card + (A \ e.J).card ≤ 2 + 2*e.steps at hW
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + S.card = e.J.card at hPart
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ S,bareDegree G z at hRaw
  have hMax := sum_le_sum (s := S) (g := fun _ => 10) (fun z _ => (bare_degree_le_independence_number G z).trans_eq ha)
  rw [sum_const,smul_eq_mul] at hMax
  have hExact : e.J.card = 10 ∧ e.floor = 63 ∧ S.card = 4 ∧ e.steps = 1 ∧ (A \ e.J).card = 0 := by
    rcases hF with h|h|h|h <;> omega
  obtain ⟨hTen,hFloor,hw,hStep,hGone⟩ := hExact
  have hxa : x ∈ A := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,⟨hy.1.symm,fun ⟨w,h₁,h₂⟩ => hy.2 ⟨w,h₂,h₁⟩⟩⟩,hxH⟩
  have hxJ := (sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hGone)) hxa
  have hPH : P ⊆ H := filter_subset _ _
  have hPc : P.card = 9 := hx9
  have hsX : S = H \ P := eq_of_subset_of_card_le (fun z hz => mem_sdiff.mpr ⟨(mem_inter.mp hz).2,
    fun hp => e.independent hxJ (mem_inter.mp hz).1 (mem_filter.mp hp).2.1.ne (mem_filter.mp hp).2.1⟩) (by
      rw [card_sdiff_of_subset hPH,hH,hPc,hw])
  have hOJ : H \ e.J = P := by
    have hEq : H \ e.J = H \ S := by ext z; simp [S]
    rw [hEq,hsX]
    ext z
    simp only [mem_sdiff]
    exact ⟨fun hz => by by_contra hh; exact hz.2 ⟨hz.1,hh⟩,
      fun hz => ⟨hPH hz,fun h => h.2 hz⟩⟩
  have hPI := (TwelveHighUpper.bare_row_independent (G := G) x).mono
    (show (↑P : Set (Fin 67)) ⊆ ↑(bareRow G x) from fun j hj => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hj).2⟩)
  have hRow (j : Fin 67) (hj : j ∈ P) : d j = bareContacts G H j := by
    apply congrArg card
    apply Subset.antisymm (filter_subset_filter _ (inter_subset_right : S ⊆ H))
    intro z hz
    change z ∈ S.filter (Bare G j)
    rw [hsX]
    have he := (mem_filter.mp hz).2
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun hzP => hPI hj hzP he.1.ne he.1⟩,he⟩
  have hyP : y ∈ P := mem_filter.mpr ⟨hyH,hy⟩
  have hOther : (∑ j ∈ O,(d j-2)) = ∑ j ∈ P,(bareContacts G H j-2) := by
    change (∑ j ∈ (H \ e.J).erase y,(d j-2)) = _
    rw [hOJ,← sum_erase_add P (fun j => bareContacts G H j-2) hyP,hy2]
    simp only [Nat.sub_self,add_zero]
    exact sum_congr rfl (fun z hz => by rw [hRow z (mem_of_mem_erase hz)])
  have hxP : x ∉ P := fun hp => (mem_filter.mp hp).2.1.ne rfl
  have hxS : x ∈ S := mem_inter.mpr ⟨hxJ,hxH⟩
  have hQ : S.erase x = Q := by
    rw [hsX]
    ext j
    simp [Q,and_left_comm]
  have hSum := sum_erase_add S (bareDegree G) hxS
  rw [hQ,hx10] at hSum
  rw [hOther] at hPay
  omega

#print axioms nine_neighbours_two_contact_extra_payment
end Erdos151.Order67.RankTenJoint
