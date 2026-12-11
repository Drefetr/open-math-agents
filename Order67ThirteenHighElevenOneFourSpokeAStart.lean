import Order67ThirteenHighElevenOneElevenStar
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! Endpoints of the (9,7) probe at a four-spoke grade-eleven hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_one_eight_four_spoke_a_successor
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (huH : u ∈ H) (hu9 : bareDegree G u = 9)
    (hu7 : spokes G H u = 7) (hp : p ∈ H) (hpu : Bare G u p)
    (hp4 : spokes G H p = 4) :
    (∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 10 ∧
      (J ∩ H).card = 4 ∧ OrdinaryLocal G J ∧
      sevenDeficit G H J ≤ 5 + 3 * (J ∩ isolates G H).card ∧
      H.filter (Bare G u) ⊆ J ∧ 8 ≤ bareContacts G J u ∧ 69 ≤ (∑ x ∈ J, bareDegree G x)) ∨
    (∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 11 ∧
      (J ∩ H).card = 6 ∧ (J ∩ isolates G H).card = 1 ∧ p ∈ J ∧
      sevenDeficit G H J = 3 ∧ 79 ≤ (∑ x ∈ J, bareDegree G x)) := by
  let U := isolates G H
  let A := bareRow G u
  let L := A \ H
  have huU : u ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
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
  let δ := sevenDeficit G H J
  let k := (J ∩ U).card
  let B := ∑ x ∈ J, bareDegree G x
  have hCap := rank_eleven_isolated_raw_deficit_cap (I := J) c hH hAlpha hIso
  change B + k ≤ 5 * J.card + 4 * (J ∩ H).card + δ at hCap
  have hCrude : B ≤ 5 * J.card + 6 * (J ∩ H).card := by
    have hHi := sum_le_sum (s := J ∩ H) (g := fun _ => 11)
      (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hHi hLo
    have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hPart
    change _ + _ = B at hPart
    have hCards := card_sdiff_add_card_inter J H
    omega
  have hK := card_le_card (inter_subset_right : J ∩ U ⊆ U)
  rw [show U.card = 1 from hOne] at hK
  change k ≤ 1 at hK
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨huH,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + δ + 2 * U.card ≤
    5 * J.card + 26 + 3 * k + (if u ∈ U then 2 else 0) at hMark
  rw [show U.card = 1 from hOne,if_neg huU] at hMark
  have hCases : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 := by omega
  rcases hCases with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    have ht4 : (J ∩ H).card = 4 := by omega
    have hm : m = 1 := by omega
    have hOld := (enlargement_chain_of_full_high_gain (H := H) hChain (by
      rw [ht4,hA2,hm])).1
    have hδCap : δ ≤ 5 + 3 * k := by omega
    have hB69 : 69 ≤ B := by omega
    refine Or.inl ⟨J,hJ,h10,ht4,hLoc,hδCap,?_,by omega,hB69⟩
    intro x hx
    obtain ⟨hxH,hux⟩ := mem_filter.mp hx
    exact hOld (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hux⟩,hxH⟩)
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    have hpA : p ∈ A ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpu⟩,hp⟩
    have ht6 : (J ∩ H).card = 6 := by omega
    have hpJ : p ∈ J := by
      by_contra hn
      have hPos := card_pos.mpr ⟨p,mem_sdiff.mpr ⟨hpA,hn⟩⟩
      omega
    have hpDef := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hpJ,hp⟩)
    change 7 - spokes G H p ≤ δ at hpDef
    have hk1 : k = 1 := by omega
    have hδ3 : δ = 3 := by omega
    have hB79 : 79 ≤ B := by omega
    exact Or.inr ⟨J,hJ,h11,ht6,hk1,hpJ,hδ3,hB79⟩

#print axioms rank_eleven_one_eight_four_spoke_a_successor
end Erdos151.Order67