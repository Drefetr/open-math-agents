import Order67ThirteenHighElevenOneNoNearEleven

/-! Budget for local ten-sets with six retained spokes and width at most four. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_one_eight_near_ten_budget
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hu : u ∈ isolates G H)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5)
    (hJ : G.IsIndepSet J) (hn : J.card = 10)
    (ht : (J ∩ H).card ≤ 4) (hr : 6 ≤ bareContacts G (J \ H) u) :
    OrdinaryLocal G J ∧ (J ∩ H).card = 4 ∧
      67 ≤ (∑ x ∈ J, bareDegree G x) ∧ sevenDeficit G H J ≤ 7 := by
  have hLoc : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨K,hK,hStep⟩ := exists_ordinary_enlargement_step hJ hNot
    have hK11 : K.card = 11 := by rw [hStep.size,hn]
    have hChain : EnlargementChain J K 1 := .step hStep.size hStep.lost (.refl K)
    have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := H) u hStep
    have hWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_eleven_one_eight_no_near_eleven c hH hAlpha hOne hu hGrade hSp hK hK11 (by omega) (by omega)
  let U := isolates G H
  let S := J ∩ H
  let P := S.filter fun x => bareDegree G x = 10
  let k := (J ∩ U).card
  let δ := sevenDeficit G H J
  let B := ∑ x ∈ J, bareDegree G x
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) u)
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hEff : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hn
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ
    (mem_sdiff.mpr ⟨isolates_subset hu,huJ⟩)
  change effective G J + bareContacts G (J \ H) u + δ + 2 * U.card ≤
    5 * J.card + 26 + 3 * k + (if u ∈ U then 2 else 0) at hMark
  rw [show U.card = 1 from hOne,if_pos hu] at hMark
  have hRet := card_le_card (filter_subset_filter (Bare G u) (sdiff_subset : J \ H ⊆ J))
  change bareContacts G (J \ H) u ≤ bareContacts G J u at hRet
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  obtain ⟨hBound,_,hPK⟩ := rank_eleven_isolated_raw_ten_discount (J := J) c hIso hGrade hSp
  change B + k ≤ 5 * J.card + 4 * S.card + P.card at hBound
  change P.card + k ≤ S.card at hPK
  have hSharp := rank_eleven_one_eight_raw_eight_deficit (J := J) c hH hAlpha hOne hGrade hSp
  change B ≤ 5 * J.card + 3 * S.card + δ at hSharp
  change S.card ≤ 4 at ht
  have hk : k = 0 := by
    have hSub : J ∩ U ⊆ U.erase u := fun x hx =>
      mem_erase.mpr ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
    have hh := card_le_card hSub
    rw [card_erase_of_mem hu,show U.card = 1 from hOne] at hh
    change k ≤ 1 - 1 at hh
    omega
  have ht4 : S.card = 4 := by omega
  have hB67 : 67 ≤ B := by omega
  have hδCap : δ ≤ 7 := by omega
  exact ⟨hLoc,ht4,hB67,hδCap⟩

#print axioms rank_eleven_one_eight_near_ten_budget
end Erdos151.Order67
