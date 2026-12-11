import Order67ThirteenHighElevenZeroSixSpokeTenRow

/-! Purity for a (9,6) high under the grade-ten and six-spoke caps. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut spokeDeficit)

open Classical in
theorem rank_eleven_six_spoke_nine_six_pure
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu6 : spokes G H u = 6) :
    PureAt G u := by
  intro v hv
  by_contra hn
  let A := bareRow G u
  let I := insert v A
  have hvA : v ∉ A := fun h => hn (mem_filter.mp h).2
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hI10 : I.card = 10 := by rw [card_insert_of_notMem hvA,hA9]
  have hI : G.IsIndepSet I := indep_insert_of_misses (TwelveHighUpper.bare_row_independent u)
    (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,hv.symm,hvx⟩)
  have hAI : A ⊆ I := subset_insert _ _
  have hLocal : OrdinaryLocal G I := by
    by_contra h
    obtain ⟨J,hJ,hStep⟩ := exists_ordinary_enlargement_step hI h
    have hLost := (card_le_card (sdiff_subset_sdiff_left J hAI)).trans hStep.lost
    have hPart := card_inter_add_card_sdiff A J
    exact rank_eleven_six_spoke_no_eleven_retaining_eight c hH hAlpha hSp hu hJ
      (by rw [hStep.size,hI10]) (by change 8 ≤ (A ∩ J).card; omega)
  have hf : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have huI : u ∉ I := by
    intro h
    exact hI h (mem_insert_self _ _) hv.ne hv
  have hAHi : (A ∩ H).card = 3 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hALo : (A \ H).card = 6 := by
    have := card_sdiff_add_card_inter A H
    omega
  have hContLow : 6 ≤ bareContacts G (I \ H) u := hALo ▸ card_le_card (fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨hAI (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,
      (mem_filter.mp (mem_sdiff.mp hx).1).2⟩)
  have hCont : 9 ≤ bareContacts G I u := hA9 ▸ card_le_card (fun x hx =>
    mem_filter.mpr ⟨hAI hx,(mem_filter.mp hx).2⟩)
  have hSub : I ∩ H ⊆ insert v (A ∩ H) := by
    intro x hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxI with rfl | hxA
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hxA,hxH⟩)
  have ht := (card_le_card hSub).trans (card_insert_le v (A ∩ H))
  have hd := rank_eleven_six_spoke_deficit (I := I) hSp
  have hCap := c.marked_budget hI (mem_sdiff.mpr ⟨hu,huI⟩)
  have hHi := sum_le_sum (s := I ∩ H) (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul] at hHi
  have hRawCap := c.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  omega

#print axioms rank_eleven_six_spoke_nine_six_pure
end Erdos151.Order67
