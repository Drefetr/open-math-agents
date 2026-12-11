import Order67ThirteenHighElevenZeroGradeEleven
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! A (9,7) high has a tight maximum successor when grade ten has at most five spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_eights_twelve_a_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (huH : u ∈ H) (hu9 : bareDegree G u = 9)
    (hu7 : spokes G H u = 7)
    (hAtypes : ∀ x ∈ H.erase z, bareDegree G x = 9 ∧ spokes G H x = 7) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 11 ∧ u ∉ J ∧
      (J ∩ H).card = 6 ∧ bareContacts G (J \ H) u = 5 ∧
      H.filter (Bare G u) ⊆ J ∧ 79 ≤ (∑ x ∈ J, bareDegree G x) ∧
      sevenDeficit G H J ≤ 2 := by
  let U := isolates G H
  let A := bareRow G u
  let L := A \ H
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hIso : ∀ x ∈ isolates G H, ∀ y ∈ H, ¬ G.Adj x y := by
    intro x hx y hy
    rw [card_eq_zero.mp hZero] at hx
    exact False.elim (notMem_empty _ hx)
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hA2 : (A ∩ H).card = 2 := by
    have hh := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at hh
    omega
  have hL7 : L.card = 7 := by
    have hh := card_sdiff_add_card_inter A H
    change L.card + (A ∩ H).card = A.card at hh
    omega
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hA
  obtain ⟨hn,hLost,_⟩ := enlargement_chain_bounds hChain
  change J.card = A.card + m at hn
  change (A \ J).card ≤ m at hLost
  have hMax := hJ.card_le_indepNum.trans_eq hAlpha
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + ((A ∩ H) \ J).card ≤ (A ∩ H).card + 2 * m at hWidth
  have hLow : 7 ≤ bareContacts G (J \ H) u + m := by
    have hLostL := (card_le_card (sdiff_subset_sdiff_left J (sdiff_subset : L ⊆ A))).trans hLost
    change (L \ J).card ≤ m at hLostL
    have hPart := card_sdiff_add_card_inter L J
    have hSub : L ∩ J ⊆ (J \ H).filter (Bare G u) := by
      intro x hx
      obtain ⟨⟨hxA,hxH⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_sdiff.mp
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,hxH⟩,(mem_filter.mp hxA).2⟩
    have hh := card_le_card hSub
    change (L ∩ J).card ≤ bareContacts G (J \ H) u at hh
    omega
  have hAll : 9 ≤ bareContacts G J u + m := by
    have hPart := card_sdiff_add_card_inter A J
    have hSub : A ∩ J ⊆ J.filter (Bare G u) := fun x hx =>
      mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩
    have hh := card_le_card hSub
    change (A ∩ J).card ≤ bareContacts G J u at hh
    omega
  have huJ : u ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  have hRawCap : B ≤ 5 * J.card + 4 * (J ∩ H).card + 2 := by
    let S := J ∩ H
    have hHi : (∑ x ∈ S, bareDegree G x) ≤ S.card * 9 + 2 := by
      by_cases hz : z ∈ S
      · have hSum := sum_le_sum (s := S.erase z) (g := fun _ => 9)
          (fun x hx => (hAtypes x (mem_erase.mpr ⟨(mem_erase.mp hx).1,(mem_inter.mp (mem_erase.mp hx).2).2⟩)).1.le)
        rw [sum_const,smul_eq_mul,card_erase_of_mem hz] at hSum
        have hAdd := sum_erase_add (f := bareDegree G) S hz
        have hCap := (bare_degree_le_independence_number G z).trans_eq hAlpha
        have hS := card_pos.mpr ⟨z,hz⟩
        omega
      · have hSum := sum_le_sum (s := S) (g := fun _ => 9) (fun x hx =>
          (hAtypes x (mem_erase.mpr ⟨fun he => hz (he ▸ hx),(mem_inter.mp hx).2⟩)).1.le)
        rw [sum_const,smul_eq_mul] at hSum
        omega
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hPart
    change _ + (∑ x ∈ S, bareDegree G x) = B at hPart
    have hCards := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCards
    change B ≤ 5 * J.card + 4 * S.card + 2
    omega
  have hK := card_le_card (inter_subset_right : J ∩ U ⊆ U)
  rw [show U.card = 0 from hZero] at hK
  change k ≤ 0 at hK
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hCases with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    have ht6 : (J ∩ H).card = 6 := by omega
    have hm : m = 2 := by omega
    have hr : bareContacts G (J \ H) u = 5 := by
      have h := card_sdiff_add_card_inter J H
      have hCap : bareContacts G (J \ H) u ≤ (J \ H).card := card_le_card (filter_subset _ _)
      omega
    have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨huH,huJ⟩)
    have hk0 : (J ∩ isolates G H).card = 0 := by rw [card_eq_zero.mp hZero,inter_empty,card_empty]
    rw [h11,hr,hZero,hk0,if_neg huU] at hMark
    have hδ : sevenDeficit G H J ≤ 2 := by omega
    have hLower : 79 ≤ B := by omega
    have hKeep := (enlargement_chain_of_full_high_gain (H := H) hChain (by rw [ht6,hA2,hm])).1
    refine ⟨J,hJ,h11,huJ,ht6,hr,?_,hLower,hδ⟩
    intro x hx
    obtain ⟨hxH,hux⟩ := mem_filter.mp hx
    exact hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hux⟩,hxH⟩)

#print axioms rank_eleven_zero_eights_twelve_a_terminal
end Erdos151.Order67
