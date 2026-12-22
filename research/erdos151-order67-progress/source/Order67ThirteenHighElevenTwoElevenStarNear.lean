import Order67ThirteenHighElevenTwoElevenFullStar
import Order67ThirteenHighElevenTwoElevenCoexistence

/-! No narrow near-spoke nine-set survives in the full grade-eleven star. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_two_eights_full_star_near_nine_impossible
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp1 : spokes G H p = 1) (hI : G.IsIndepSet I) (hn : I.card = 9)
    (ht : (I ∩ H).card ≤ 2) (hr : 6 ≤ bareContacts G (I \ H) s) : False := by
  obtain ⟨_,_,hOther,_⟩ := rank_eleven_two_eights_grade_eleven_full_star c hH hAlpha hTwo hp hp11 hp1
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSize,hLost,_⟩ := enlargement_chain_bounds hChain
  have hMax := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  let L := (I \ H).filter (Bare G s)
  have hL6 : 6 ≤ L.card := hr
  have hRet : 6 ≤ bareContacts G (J \ H) s + m := by
    have hSubI : L ⊆ I := (filter_subset _ _).trans sdiff_subset
    have hLostL := (card_le_card (sdiff_subset_sdiff_left J hSubI)).trans hLost
    have hPart := card_sdiff_add_card_inter L J
    have hSub : L ∩ J ⊆ (J \ H).filter (Bare G s) := by
      intro x hx
      obtain ⟨⟨hxI,hxs⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_filter.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxI).2⟩,hxs⟩
    have hh := card_le_card hSub
    change (L ∩ J).card ≤ bareContacts G (J \ H) s at hh
    omega
  have hsJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) s)
  have hMono := card_le_card (filter_subset_filter (Bare G s) (sdiff_subset : J \ H ⊆ J))
  change bareContacts G (J \ H) s ≤ bareContacts G J s at hMono
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSplit
  have hCards := card_sdiff_add_card_inter J H
  have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  by_cases hpJ : p ∈ J
  · have hpS : p ∈ J ∩ H := mem_inter.mpr ⟨hpJ,hp⟩
    have hPos : 0 < (J ∩ H).card := card_pos.mpr ⟨p,hpS⟩
    have hHi := sum_le_sum (s := (J ∩ H).erase p) (g := fun _ => 8)
      (fun x hx => hOther x (mem_inter.mp (mem_erase.mp hx).2).2 (mem_erase.mp hx).1)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hpS] at hHi
    have hAdd := sum_erase_add (J ∩ H) (bareDegree G) hpS
    have hCo := (rank_eleven_two_eights_grade_eleven_coexistence c hH hAlpha hTwo hp hp11 hJ hpJ).2
    have hK := card_le_card (inter_subset_right : J ∩ isolates G H ⊆ isolates G H)
    rw [hTwo] at hK
    rcases hCases with h9 | h10 | h11
    · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
      omega
    · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
      omega
    · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
      omega
  · have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 8)
      (fun x hx => hOther x (mem_inter.mp hx).2 (fun h => hpJ (h ▸ (mem_inter.mp hx).1)))
    rw [sum_const,smul_eq_mul] at hHi
    rcases hCases with h9 | h10 | h11
    · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
      omega
    · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
      omega
    · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
      omega

#print axioms rank_eleven_two_eights_full_star_near_nine_impossible
end Erdos151.Order67
