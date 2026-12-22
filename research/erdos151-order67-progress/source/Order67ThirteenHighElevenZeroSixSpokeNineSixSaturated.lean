import Order67ThirteenHighElevenZeroSixSpokeNineSixSuccessor

/-! A nine-six terminal consuming all three deficit units has exact omitted contacts. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)

open Classical in
theorem rank_eleven_six_spoke_nine_six_step_exact_columns
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6)
    (hJ : G.IsIndepSet J) (hStep : OrdinaryEnlargementStep G (bareRow G u) J)
    (hScore : (∑ x ∈ J ∩ H, bareDegree G x) ≤ 44)
    (hDef : (∑ x ∈ J ∩ H, (6 - spokes G H x)) = 3) :
    ∀ w ∈ (H \ J).erase u, bareContacts G (J ∩ H) w = 2 := by
  obtain ⟨hLoc,hWidth,hRet,hLow,_,_⟩ :=
    rank_eleven_six_spoke_nine_six_step_profile c hH hAlpha hSp hGrade hu hu9 hu6 hJ hStep
  let A := bareRow G u
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hJ10 : J.card = 10 := by rw [hStep.size,hA9]
  have huJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have huO : u ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,huJ⟩
  have hPart := card_sdiff_add_card_inter J H
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hCap := c.marked_budget hJ (mem_sdiff.mpr ⟨hu,huJ⟩)
  have hδ := rank_eleven_six_spoke_deficit (I := J) hSp
  have hShort : markedShortage G H J u = 0 := by omega
  have hAHi : (A ∩ H).card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hUC : 3 ≤ bareContacts G (J ∩ H) u := hAHi ▸ card_le_card (fun x hx =>
    mem_filter.mpr ⟨mem_inter.mpr ⟨hRet hx,(mem_inter.mp hx).2⟩,(mem_filter.mp (mem_inter.mp hx).1).2⟩)
  have hSplit := bareContacts_partition (G := G) (I := J) (H := H) u
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
  have hb := c.raw_partition_bound J
  have hE := sum_erase_add (univ \ J) (fun x => bareContacts G J x - 2) huO
  intro w hw
  have hwO : w ∈ (univ \ J).erase u := mem_erase.mpr ⟨(mem_erase.mp hw).1,
    mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp (mem_erase.mp hw).2).2⟩⟩
  have hPoint := single_le_sum (s := (univ \ J).erase u) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hwO
  have hSh := single_le_sum (s := (H \ J).erase u) (f := fun x => 2 - bareContacts G (J ∩ H) x)
    (fun _ _ => Nat.zero_le _) hw
  change 2 - bareContacts G (J ∩ H) w ≤ markedShortage G H J u at hSh
  have hwCnt : bareContacts G (J ∩ H) w ≤ bareContacts G J w :=
    card_le_card (filter_subset_filter _ inter_subset_left)
  omega

#print axioms rank_eleven_six_spoke_nine_six_step_exact_columns
end Erdos151.Order67
