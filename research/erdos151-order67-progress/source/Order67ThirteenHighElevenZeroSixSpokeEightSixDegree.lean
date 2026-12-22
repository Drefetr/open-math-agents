import Order67ThirteenHighElevenZeroSixSpokeNineExtras

/-! A type-(8,6) high has ordinary degree at most ten under the grade-nine cap. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighEleven (nonbareOrdinary nonbare_ord_card nonbare_ord_no_triangle bare_row_union_nonbare_independent)

open Classical in
theorem rank_eleven_six_spoke_eight_six_degree_le_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu8 : bareDegree G u = 8) (hu6 : spokes G H u = 6) :
    G.degree u ≤ 10 := by
  let A := bareRow G u
  let E := nonbareOrdinary G u
  have hA8 : A.card = 8 := (TwelveHighUpper.bare_row_card u).trans hu8
  have hAS : (A ∩ H).card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hAL : (A \ H).card = 6 := by
    have h := card_sdiff_add_card_inter A H
    omega
  have hClique : G.IsClique (E : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hn
    let T : Finset (Fin 67) := {x,y}
    have hTI : G.IsIndepSet T :=
      indep_insert_of_misses (by simp) (fun z hz => by rw [mem_singleton.mp hz]; exact hn)
    have hTE : T ⊆ E := insert_subset hx (singleton_subset_iff.mpr hy)
    let I := A ∪ T
    obtain ⟨hI,hDis⟩ := bare_row_union_nonbare_independent hTI hTE
    change G.IsIndepSet I at hI
    have hTC : T.card = 2 := card_pair hxy
    have hI10 : I.card = 10 := by
      change (A ∪ T).card = _
      rw [card_union_of_disjoint hDis,hA8,hTC]
    have hSub : I ∩ H ⊆ (A ∩ H) ∪ T := by
      intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      exact (mem_union.mp hxI).elim
        (fun h => mem_union_left _ (mem_inter.mpr ⟨h,hxH⟩)) (mem_union_right _)
    have hWidth := (card_le_card hSub).trans (card_union_le _ _)
    have hLo : 6 ≤ bareContacts G (I \ H) u := hAL ▸ card_le_card (fun z hz =>
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ (mem_sdiff.mp hz).1,(mem_sdiff.mp hz).2⟩,
        (mem_filter.mp (mem_sdiff.mp hz).1).2⟩)
    have hCont : 8 ≤ bareContacts G I u := hA8 ▸ card_le_card (fun z hz =>
      mem_filter.mpr ⟨mem_union_left _ hz,(mem_filter.mp hz).2⟩)
    have huI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) u)
    have hLoc := rank_eleven_six_spoke_ten_local_of_four_retained_lows c hH hAlpha hSp
      (fun z hz => (hGrade z hz).trans (Nat.le_add_right _ _)) hu hI hI10 (by omega)
    have hf : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLoc hI10
    have hb := c.raw_partition_bound I
    have hPart := card_sdiff_add_card_inter I H
    have hHi := sum_le_sum (s := I ∩ H) (g := fun _ => 9) (fun z hz => hGrade z (mem_inter.mp hz).2)
    rw [sum_const,smul_eq_mul] at hHi
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ z ∈ I, bareDegree G z) = effective G I + _ at hRaw
    have hEx := single_le_sum (s := univ \ I) (f := fun z => bareContacts G I z - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huI⟩)
    omega
  have hBound : E.card ≤ 2 := by
    by_contra! hn
    obtain ⟨T,hTE,hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    exact nonbare_ord_no_triangle c.fourFree u (coe_subset.mpr hTE)
      ⟨hClique.subset (coe_subset.mpr hTE),hT3⟩
  have h := nonbare_ord_card (G := G) u
  change E.card + bareDegree G u = G.degree u at h
  omega

#print axioms rank_eleven_six_spoke_eight_six_degree_le_ten
end Erdos151.Order67
