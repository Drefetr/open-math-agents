import Order67ThirteenHighElevenZeroSixSpokeRetentionCost
import Order67ThirteenHighElevenZeroSixSpokeTenRow
import Order67TwelveHighElevenSevenConeGradeNine

/-! Ordinary extra neighbors of a grade-nine high form a clique at rank eleven. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighEleven (nonbareOrdinary nonbare_ord_card nonbare_ord_no_triangle
  bare_row_union_nonbare_independent)

open Classical in
theorem rank_eleven_six_spoke_grade_nine_extras_clique
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) :
    G.IsClique (nonbareOrdinary G u : Set (Fin 67)) ∧ G.degree u ≤ 11 := by
  let E := nonbareOrdinary G u
  have hClique : G.IsClique (E : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hn
    let T : Finset (Fin 67) := {x,y}
    have hTI : G.IsIndepSet T :=
      indep_insert_of_misses (by simp) (fun z hz => by rw [mem_singleton.mp hz]; exact hn)
    have hTE : T ⊆ E := insert_subset hx (singleton_subset_iff.mpr hy)
    let A := bareRow G u
    let I := A ∪ T
    obtain ⟨hI,hDis⟩ := bare_row_union_nonbare_independent hTI hTE
    have hAC : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
    have hTC : T.card = 2 := card_pair hxy
    have hI11 : I.card = 11 := by
      change (A ∪ T).card = _
      rw [card_union_of_disjoint hDis,hAC,hTC]
    have hR : A ∩ I = A := inter_eq_left.mpr subset_union_left
    have hRet : 8 ≤ (A ∩ I).card := by rw [hR,hAC]; decide
    exact rank_eleven_six_spoke_no_eleven_retaining_eight c hH hAlpha hSp hu hI hI11 hRet
  have hBound : E.card ≤ 2 := by
    by_contra! hn
    obtain ⟨T,hTE,hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    exact nonbare_ord_no_triangle c.fourFree u (coe_subset.mpr hTE)
      ⟨hClique.subset (coe_subset.mpr hTE),hT3⟩
  have h := nonbare_ord_card (G := G) u
  change E.card + bareDegree G u = G.degree u at h
  exact ⟨hClique,by omega⟩

open Classical in
theorem rank_eleven_six_spoke_nine_five_impure_forces_grade_nine_mates
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu5 : spokes G H u = 5)
    (hv : G.Adj u v) (hNonbare : ¬ Bare G u v)
    (hw : w ∈ H) (huw : Bare G u w) :
    v ∈ H ∧ bareDegree G v = 9 ∧ bareDegree G w = 9 := by
  let A := bareRow G u
  let I := insert v A
  have hvA : v ∉ A := fun h => hNonbare (mem_filter.mp h).2
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card u).trans hu9
  have hI10 : I.card = 10 := by rw [card_insert_of_notMem hvA,hA9]
  have hI : G.IsIndepSet I := indep_insert_of_misses (TwelveHighUpper.bare_row_independent u)
    (fun x hx hvx => (mem_filter.mp hx).2.2 ⟨v,hv.symm,hvx⟩)
  have huI : u ∉ I := fun h => hI h (mem_insert_self _ _) hv.ne hv
  have hwI : w ∈ I := mem_insert_of_mem (mem_filter.mpr ⟨mem_univ _,huw⟩)
  have hAI : A ⊆ I := subset_insert _ _
  have hHi : (A ∩ H).card = 4 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + spokes G H u = bareDegree G u at h
    omega
  have hAL : (A \ H).card = 5 := by
    have := card_sdiff_add_card_inter A H
    omega
  have hLow : 5 ≤ bareContacts G (I \ H) u := hAL ▸ card_le_card (fun x hx =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨hAI (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩,
      (mem_filter.mp (mem_sdiff.mp hx).1).2⟩)
  have hCont : 9 ≤ bareContacts G I u := hA9 ▸ card_le_card (fun x hx =>
    mem_filter.mpr ⟨hAI hx,(mem_filter.mp hx).2⟩)
  have hLoc := rank_eleven_six_spoke_ten_local_of_four_retained_lows c hH hAlpha hSp
    (fun x hx => (hGrade x hx).trans (Nat.le_add_right _ _)) hu hI hI10 (by omega)
  have hf : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLoc hI10
  have hUpper : I ∩ H ⊆ insert v (A ∩ H) := by
    intro x hx
    obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
    rcases mem_insert.mp hxI with rfl | hxA
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_inter.mpr ⟨hxA,hxH⟩)
  have hWidth := (card_le_card hUpper).trans (card_insert_le v (A ∩ H))
  have hB := c.raw_partition_bound I
  have hPart := card_sdiff_add_card_inter I H
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u,huI⟩)
  have hHsum := sum_le_sum (s := I ∩ H) (g := fun _ => 9) (fun x hx => hGrade x (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at hHsum
  have hFive : (I ∩ H).card = 5 := by omega
  have hvH : v ∈ H := by
    by_contra hn
    have hs : I ∩ H ⊆ A ∩ H := by
      intro x hx
      obtain ⟨hxI,hxH⟩ := mem_inter.mp hx
      exact mem_inter.mpr ⟨(mem_insert.mp hxI).resolve_left (fun h => hn (h ▸ hxH)),hxH⟩
    have := card_le_card hs
    omega
  have hEach (x : Fin 67) (hx : x ∈ I ∩ H) : bareDegree G x = 9 := by
    have hR := sum_le_sum (s := (I ∩ H).erase x) (g := fun _ => 9)
      (fun z hz => hGrade z (mem_inter.mp (mem_of_mem_erase hz)).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hFive] at hR
    have hR' := sum_erase_add (I ∩ H) (bareDegree G) hx
    have hg := hGrade x (mem_inter.mp hx).2
    omega
  exact ⟨hvH,hEach v (mem_inter.mpr ⟨mem_insert_self _ _,hvH⟩),
    hEach w (mem_inter.mpr ⟨hwI,hw⟩)⟩

#print axioms rank_eleven_six_spoke_grade_nine_extras_clique
#print axioms rank_eleven_six_spoke_nine_five_impure_forces_grade_nine_mates
end Erdos151.Order67
