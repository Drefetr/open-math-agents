import Order67PEmptyEightOnePairPurity

/-! Choice of the other doubles' leaves in a single-center terminal. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_eight_one_pair_single_keeps_double_leaves
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p q : Fin 67}
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let P := U.filter fun y => bareContacts G U y = 1
    P.card = 2 →
    (∀ x ∈ U, bareContacts G H x = 1) →
    p ∈ X → p ∈ J → bareContacts G U p = 1 → Bare G u p →
    q ∈ X → bareContacts G U q = 2 →
    G.IsIndepSet J →
    ((J ∩ U).card = 5 ∨ (J ∩ U).card = 6) →
    (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
        (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
          (if y ∈ U then 1 else 0))) + 10 ≤ 2 * (J ∩ U).card →
    ∀ w ∈ U, Bare G w q → w ∈ J := by
  intro U X P hPm hOne hpX hpJ hp1 hup hqX hq2 hJ hk hBudget w hw hwq
  have hUH : U ⊆ H := filter_subset _ _
  have hpq : p ≠ q := fun he => by rw [he,hq2] at hp1; omega
  rcases hk with h5 | h6
  · have hPair := noP_eight_paired_omissions hUH hOne hJ
    change P.card ≤ 2 * (P \ J).card at hPair
    let T := J ∩ X
    have hBound := noP_eight_selected_centres_omission_bound hUH hOne hJ
      (inter_subset_left : T ⊆ J) (inter_subset_right : T ⊆ X)
    change (P \ J).card + (∑ x ∈ T, bareContacts G U x) ≤ (U \ J).card at hBound
    have hUp := card_sdiff_add_card_inter U J
    rw [inter_comm U J,show U.card = 8 from hCount,h5] at hUp
    have hqJ : q ∉ J := by
      intro h
      have hSub : ({p,q} : Finset (Fin 67)) ⊆ T := insert_subset (mem_inter.mpr ⟨hpJ,hpX⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨h,hqX⟩))
      have hh := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G U x) hSub
        (fun _ _ _ => Nat.zero_le _)
      rw [sum_pair hpq,hp1,hq2] at hh
      omega
    have hUnique : H.filter (Bare G w) = {q} := by
      symm
      apply eq_of_subset_of_card_le (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp hqX).1,hwq⟩))
      rw [card_singleton]
      exact (hOne w hw).le
    have hwu : w ≠ u := by
      intro he
      have h : p ∈ H.filter (Bare G w) := mem_filter.mpr ⟨(mem_sdiff.mp hpX).1,he.symm ▸ hup⟩
      rw [hUnique] at h
      exact hpq (mem_singleton.mp h)
    by_contra hwJ
    have hwY : w ∈ (H \ J).erase u := mem_erase.mpr ⟨hwu,mem_sdiff.mpr ⟨hUH hw,hwJ⟩⟩
    have h := (noP_eight_mixed_five_saturates h5 hBudget).2 w hwY
    rw [if_pos (mem_filter.mp hw).2] at h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((J ∩ H).filter (Bare G w)).card from h)
    obtain ⟨⟨hxJ,hxH⟩,hwx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
    have hh : x ∈ H.filter (Bare G w) := mem_filter.mpr ⟨hxH,hwx⟩
    rw [hUnique] at hh
    exact hqJ ((mem_singleton.mp hh) ▸ hxJ)
  · have hEq : (U \ J).card = 1 + bareContacts G U p := by
      have h := card_sdiff_add_card_inter U J
      rw [inter_comm U J,show U.card = 8 from hCount,h6] at h
      omega
    exact noP_eight_tight_hub_omissions_include_other_leaves hUH hOne hJ hpJ hpX
      (m := 1) hPm hEq w hw q hqX hpq.symm hwq

#print axioms noP_eight_one_pair_single_keeps_double_leaves

open Classical in
theorem noP_eight_grade_nine_leaf_terminal_no_offroot
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hJ : G.IsIndepSet J) (hLoc : OrdinaryLocal G J) (hn : J.card = 12) (ht : (J ∩ H).card = 7)
    (huJ : u ∉ J) (hpJH : p ∈ J ∩ H) (hup : Bare G u p)
    (hr : 5 ≤ bareContacts G (J \ H) u) :
    ∀ x, x ≠ u → bareContacts G J x ≤ 2 := by
  have hRaw : (∑ x ∈ J, bareDegree G x) ≤ 88 := by
    have hUpper := sum_le_sum (s := J ∩ H) (g := fun _ => 9) (fun x hx => hGrade x (mem_inter.mp hx).2)
    have hLower := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rw [sum_const,smul_eq_mul] at hUpper hLower
    have hCards := card_sdiff_add_card_inter J H
    have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hSum
    omega
  exact bare_mixed_local_twelve_no_excess_off_root hG hNo14 hJ hLoc hn huJ hpJH hup hr hRaw

#print axioms noP_eight_grade_nine_leaf_terminal_no_offroot

open Classical in
theorem noP_eight_pure_witness_meets_discarded
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p w : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H)
    (hup : Bare G u p) (hwH : w ∈ H) (hwu : w ≠ u) (hwp : w ≠ p)
    (hMiss : ¬ G.Adj p w) (hPure : ∀ x, G.Adj w x → Bare G w x)
    (hJ : G.IsIndepSet J) (hCap : bareContacts G J w ≤ 2)
    (hEither : w ∈ J ∨ 2 ≤ bareContacts G (J ∩ H) w) :
    ∃ x ∈ ((lows H).filter (Bare G u)) \ J, Bare G x w := by
  let C := (lows H).filter (Bare G u)
  have hMeet : ∃ x ∈ C, G.Adj w x := by
    by_contra! hn
    have hClique := noP_highs_missing_eight_low_spokes_form_clique hG hNo14 hH hLow hSpokes hAlpha hP huH hu8
    have hpM : p ∈ H.filter (fun y => y ≠ u ∧ ∀ x ∈ C, ¬ G.Adj y x) :=
      mem_filter.mpr ⟨hpH,hup.1.ne.symm,fun x hx h => hup.2 ⟨x,(mem_filter.mp hx).2.1.symm,h.symm⟩⟩
    have hwM : w ∈ H.filter (fun y => y ≠ u ∧ ∀ x ∈ C, ¬ G.Adj y x) :=
      mem_filter.mpr ⟨hwH,hwu,hn⟩
    exact hMiss (hClique p hpM w hwM hwp.symm)
  obtain ⟨x,hx,hwx⟩ := hMeet
  have hBare := hPure x hwx
  have hxH := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hxJ : x ∉ J := by
    intro hh
    rcases hEither with hwJ | hwTwo
    · exact hJ hwJ hh hwx.ne hwx
    · have hSub : insert x ((J ∩ H).filter (Bare G w)) ⊆ J.filter (Bare G w) :=
        insert_subset (mem_filter.mpr ⟨hh,hBare⟩) (filter_subset_filter _ inter_subset_left)
      have h := card_le_card hSub
      rw [card_insert_of_notMem (fun he => hxH (mem_inter.mp (mem_filter.mp he).1).2)] at h
      change bareContacts G (J ∩ H) w + 1 ≤ bareContacts G J w at h
      omega
  exact ⟨x,mem_sdiff.mpr ⟨hx,hxJ⟩,
    ⟨hBare.1.symm,fun ⟨y,hy₁,hy₂⟩ => hBare.2 ⟨y,hy₂,hy₁⟩⟩⟩

#print axioms noP_eight_pure_witness_meets_discarded
end Erdos151.Order67.ThirteenHighThirteen
