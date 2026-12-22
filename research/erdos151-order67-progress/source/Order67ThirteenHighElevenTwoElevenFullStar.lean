import Order67ThirteenHighElevenTwoElevenStar
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! A one-spoke grade-eleven high sees all ten nonisolated highs, which are independent. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_two_eights_grade_eleven_full_star
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp1 : spokes G H p = 1) :
    let U := isolates G H
    let S := H \ insert p U
    H.filter (Bare G p) = S ∧ G.IsIndepSet S ∧
    (∀ v ∈ H, v ≠ p → bareDegree G v ≤ 8) ∧
    ∃ s ∈ S, spokes G H s = 7 ∧ Bare G p s := by
  intro U S
  let A := bareRow G p
  obtain ⟨hpU,hSub,hCard,_,hInd,_⟩ := rank_eleven_two_eights_grade_eleven_high_split c hH hAlpha hTwo hp hp11
  change H.filter (Bare G p) ⊆ S at hSub
  have hS10 : S.card = 10 := by
    rw [card_sdiff_of_subset (insert_subset hp isolates_subset),card_insert_of_notMem hpU,
      show U.card = 2 from hTwo,hH]
  have he : H.filter (Bare G p) = S := eq_of_subset_of_card_le hSub (by omega)
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have hSI : G.IsIndepSet S := he ▸ hInd
  have hOther (v : Fin 67) (hv : v ∈ H) (hvp : v ≠ p) : bareDegree G v ≤ 8 := by
    by_cases hvU : v ∈ U
    · exact (rank_eleven_isolated_high_grade_eight hIso hvU).le
    have hvS : v ∈ S := mem_sdiff.mpr ⟨hv,fun h => (mem_insert.mp h).elim hvp hvU⟩
    have hOne : H.filter (Bare G v) ⊆ {p} := by
      intro x hx
      obtain ⟨hxH,hvx⟩ := mem_filter.mp hx
      by_cases hxp : x = p
      · exact mem_singleton.mpr hxp
      by_cases hxU : x ∈ U
      · exact (hIso x hxU v hv hvx.1.symm).elim
      · have hxS : x ∈ S := mem_sdiff.mpr ⟨hxH,fun h => (mem_insert.mp h).elim hxp hxU⟩
        exact (hSI hvS hxS hvx.1.ne hvx.1).elim
    have hB := card_le_card hOne
    rw [card_singleton] at hB
    change bareContacts G H v ≤ 1 at hB
    have hCut := bareContacts_partition (G := G) (I := univ) (H := H) v
    rw [univ_inter] at hCut
    change spokes G H v + bareContacts G H v = bareDegree G v at hCut
    have h8 : spokes G H v ≠ 8 := fun h => hvU (mem_filter.mpr ⟨hv,h⟩)
    have hCap := c.spokesCap v hv
    omega
  refine ⟨he,hSI,hOther,?_⟩
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent p
  have hA11 : A.card = 11 := (TwelveHighUpper.bare_row_card p).trans hp11
  have hpA : p ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hAU : A ∩ U = ∅ := eq_empty_iff_forall_notMem.mpr fun x hx =>
    hIso x (mem_inter.mp hx).2 p hp (mem_filter.mp (mem_inter.mp hx).1).2.1.symm
  have hAS : A ∩ H = S := by
    change bareRow G p ∩ H = _
    rw [←he]
    ext x
    simp [bareRow,and_comm]
  have hRet : bareContacts G (A \ H) p = 1 := by
    have he : (A \ H).filter (Bare G p) = (lows H).filter (Bare G p) := by
      ext x
      simp [A,bareRow,lows,and_comm]
    change ((A \ H).filter (Bare G p)).card = 1
    rw [he]
    exact hp1
  have hf : 74 ≤ effective G A := effective_floor_at_local_eleven c.fourFree c.no14 hA
    (ordinary_local_of_maximum_independent hA (hA11.trans hAlpha.symm)) hA11
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hA (mem_sdiff.mpr ⟨hp,hpA⟩)
  rw [hRet,hA11,hTwo,hAU,card_empty,if_neg hpU] at hMark
  have hδ : sevenDeficit G H A ≤ 2 := by omega
  by_contra! hNo
  have hEach (s : Fin 67) (hs : s ∈ A ∩ H) : 1 ≤ 7 - spokes G H s := by
    have hsS : s ∈ S := hAS ▸ hs
    have hsB := (mem_filter.mp (show s ∈ H.filter (Bare G p) from he.symm ▸ hsS)).2
    have hs7 : spokes G H s ≠ 7 := fun h => hNo s hsS h hsB
    have hs8 : spokes G H s ≠ 8 := by
      intro h
      have hMem : s ∈ A ∩ U := mem_inter.mpr ⟨(mem_inter.mp hs).1,mem_filter.mpr ⟨(mem_inter.mp hs).2,h⟩⟩
      rw [hAU] at hMem
      exact notMem_empty _ hMem
    have hSp := c.spokesCap s (mem_inter.mp hs).2
    omega
  have hSum := sum_le_sum (f := fun _ => 1) hEach
  rw [sum_const,smul_eq_mul,hAS,hS10,mul_one] at hSum
  have hδ' : (∑ i ∈ S, (7 - spokes G H i)) ≤ 2 := by simpa only [sevenDeficit,hAS] using hδ
  omega

#print axioms rank_eleven_two_eights_grade_eleven_full_star
end Erdos151.Order67
