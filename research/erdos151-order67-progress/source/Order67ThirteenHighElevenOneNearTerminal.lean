import Order67ThirteenHighElevenOneIsolation
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! Narrow near-eight enlargements at one isolate under the grade-ten spoke cap. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_one_eight_no_narrow_near_terminal
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hu : u ∈ isolates G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5)
    (hJ : G.IsIndepSet J) (hLoc : OrdinaryLocal G J)
    (hSize : 9 ≤ J.card) (hWidth : (J ∩ H).card + 17 ≤ 2 * J.card)
    (hRet : 16 ≤ bareContacts G (J \ H) u + J.card) : False := by
  let U := isolates G H
  let k := (J ∩ U).card
  let P := (J ∩ H).filter fun x => bareDegree G x = 10
  let δ := sevenDeficit G H J
  let B := ∑ x ∈ J, bareDegree G x
  have hUp := hJ.card_le_indepNum.trans_eq hAlpha
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hk : k = 0 := by
    have hSub : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem hu,show U.card = 1 from hOne] at hh
    change k ≤ 1 - 1 at hh
    omega
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ
    (mem_sdiff.mpr ⟨isolates_subset hu,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + δ + 2 * U.card ≤
    5 * J.card + 26 + 3 * k + (if u ∈ U then 2 else 0) at hMark
  rw [show U.card = 1 from hOne,if_pos hu] at hMark
  obtain ⟨hRaw,hδP,hPk⟩ := rank_eleven_isolated_raw_ten_discount (J := J) c hIso hGrade hSp
  change B + k ≤ 5 * J.card + 4 * (J ∩ H).card + P.card at hRaw
  change 2 * P.card ≤ δ at hδP
  change P.card + k ≤ (J ∩ H).card at hPk
  have he := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at he
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hSub := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset : J \ H ⊆ J))
  change bareContacts G (J \ H) u ≤ bareContacts G J u at hSub
  rcases (show J.card = 9 ∨ J.card = 10 ∨ J.card = 11 by omega) with h9 | h10 | h11
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine c.fourFree c.no14 hJ hLoc h9
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc h10
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLoc h11
    omega

#print axioms rank_eleven_one_eight_no_narrow_near_terminal
end Erdos151.Order67

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_no_narrow_near_start
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hu : u ∈ isolates G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5)
    (hI : G.IsIndepSet I) (hSize : 9 ≤ I.card)
    (hWidth : (I ∩ H).card + 17 ≤ 2 * I.card)
    (hRet : 16 ≤ bareContacts G (I \ H) u + I.card) : False := by
  obtain ⟨J,m,hJ,hLoc,hChain⟩ := exists_ordinary_local_after_enlargements hI
  obtain ⟨hSizeJ,hLost,_⟩ := enlargement_chain_bounds hChain
  have hWidthJ := enlargement_chain_high_count (H := H) hChain
  let R := (I \ H).filter (Bare G u)
  have hR : R ⊆ I := (filter_subset _ _).trans sdiff_subset
  have hLoss := (card_le_card (sdiff_subset_sdiff_left J hR)).trans hLost
  have hContact : R ∩ J ⊆ (J \ H).filter (Bare G u) := by
    intro x hx
    obtain ⟨⟨hxI,hxu⟩,hxJ⟩ := (mem_inter.mp hx).imp_left mem_filter.mp
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxI).2⟩,hxu⟩
  have hKeep := card_le_card hContact
  have hParts := card_sdiff_add_card_inter R J
  change 16 ≤ R.card + I.card at hRet
  change (R ∩ J).card ≤ bareContacts G (J \ H) u at hKeep
  exact rank_eleven_one_eight_no_narrow_near_terminal c hH hAlpha hOne hu hGrade hSp hJ hLoc
    (by omega) (by omega) (by omega)

#print axioms rank_eleven_one_eight_no_narrow_near_start
end Erdos151.Order67
