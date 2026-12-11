import Order67ThirteenHighElevenZeroSixSpokeTenRow

/-! Grade-nine rows with four low spokes have only local successors at size ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_six_spoke_no_eleven_retaining_seven_with_two_lows
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hRet : 7 ≤ (bareRow G u ∩ I).card) (hLo : 2 ≤ bareContacts G (I \ H) u) : False := by
  let R := bareRow G u ∩ I
  let S := I ∩ H
  let d := ∑ x ∈ S, (6 - spokes G H x)
  change 7 ≤ R.card at hRet
  have hHighSub : R ∩ H ⊆ S := by
    intro x hx
    obtain ⟨hxR,hxH⟩ := mem_inter.mp hx
    exact mem_inter.mpr ⟨(mem_inter.mp hxR).2,hxH⟩
  have hLowSub : R \ H ⊆ (I \ H).filter (Bare G u) := by
    intro x hx
    obtain ⟨hxR,hxH⟩ := mem_sdiff.mp hx
    obtain ⟨hxA,hxI⟩ := mem_inter.mp hxR
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI,hxH⟩,(mem_filter.mp hxA).2⟩
  have hCont : 7 ≤ bareContacts G I u := hRet.trans (card_le_card (show R ⊆ I.filter (Bare G u) from
    fun x hx => mem_filter.mpr ⟨(mem_inter.mp hx).2,(mem_filter.mp (mem_inter.mp hx).1).2⟩))
  have huI : u ∉ I := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
  have hRLo := card_le_card hLowSub
  change (R \ H).card ≤ bareContacts G (I \ H) u at hRLo
  have hRHi := card_le_card hHighSub
  have hPartR := card_sdiff_add_card_inter R H
  have hCap := (rank_eleven_six_spoke_local_eleven_budget (u := u) c hH hAlpha hSp hI hI11).2
    (mem_sdiff.mpr ⟨hu,huI⟩)
  change S.card + d + bareContacts G (I \ H) u ≤ 7 at hCap
  have hHi := sum_le_sum (s := S) (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hHi
  change (∑ x ∈ S, bareDegree G x) ≤ S.card * 9 + d at hHi
  have hRawCap := c.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hPart
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hf : 74 ≤ effective G I :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI
      (ordinary_local_of_maximum_independent hI (hI11.trans hAlpha.symm)) hI11
  change _ ≤ 5 * (I \ H).card + ∑ x ∈ S, bareDegree G x at hRawCap
  omega

#print axioms rank_eleven_six_spoke_no_eleven_retaining_seven_with_two_lows

open Classical in
theorem rank_eleven_six_spoke_nine_row_successor_local
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu4 : 4 ≤ spokes G H u)
    (hI : G.IsIndepSet I) (hStep : OrdinaryEnlargementStep G (bareRow G u) I) :
    OrdinaryLocal G I := by
  by_contra hn
  obtain ⟨J,hJ,hStepJ⟩ := exists_ordinary_enlargement_step hI hn
  let A := bareRow G u
  let C := (ElevenHighThirteen.lows H).filter (Bare G u)
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hJ11 : J.card = 11 := by rw [hStepJ.size,hStep.size,hA9]
  have hChain : EnlargementChain A J 2 :=
    .step hStep.size hStep.lost (.step hStepJ.size hStepJ.lost (.refl J))
  have hLost := (enlargement_chain_bounds hChain).2.1
  have hPart := card_inter_add_card_sdiff A J
  have hRet : 7 ≤ (A ∩ J).card := by omega
  have hCA : C ⊆ A := fun x hx => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have hKeep := enlargement_chain_retains_lows hChain (empty_subset _) hCA (by simp)
  simp at hKeep
  have hSub : C ∩ J ⊆ (J \ H).filter (Bare G u) := by
    intro x hx
    obtain ⟨hxC,hxJ⟩ := mem_inter.mp hx
    obtain ⟨hxL,hxBare⟩ := mem_filter.mp hxC
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxJ,(mem_sdiff.mp hxL).2⟩,hxBare⟩
  have hLow := card_le_card hSub
  change (C ∩ J).card ≤ bareContacts G (J \ H) u at hLow
  change 4 ≤ C.card at hu4
  exact rank_eleven_six_spoke_no_eleven_retaining_seven_with_two_lows
    c hH hAlpha hSp hGrade hu hJ hJ11 hRet (by omega)

#print axioms rank_eleven_six_spoke_nine_row_successor_local
end Erdos151.Order67
