import Order67PEmptyNoGradeThirteen
import Order67PEmptyMaximumBudget

/-! Exclude grade twelve in the large eight-spoke classes. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent)

open Classical in
theorem noP_bare_grade_ne_twelve_of_eight_spoke_count_ge_seven
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 7 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≠ 12 := by
  intro hb
  let c := spokes G H u
  let U := H.filter fun y => spokes G H y = 8
  let A := bareRow G u
  have ha : 7 ≤ U.card := hCount
  have hc5 : c ≤ 5 := by
    have h := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hu
    change bareDegree G u + c ≤ 17 at h
    omega
  have hu8 : c ≠ 8 := by omega
  have huU : u ∉ U := fun h => hu8 (mem_filter.mp h).2
  have hA12 : A.card = 12 := (bare_row_card u).trans hb
  have hAI : G.IsIndepSet A := bare_row_independent u
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have htA : (A ∩ H).card + c = 12 := by
    have h := (bare_row_cut (G := G) (H := H) u).1
    change (A ∩ H).card + c = bareDegree G u at h
    omega
  have hvExists : (A ∩ U).Nonempty := by
    by_contra hNone
    have hEmpty : A ∩ U = ∅ := not_nonempty_iff_eq_empty.mp hNone
    by_cases hLocal : OrdinaryLocal G A
    · have hFloor : 84 ≤ effective G A := effective_floor_at_local_twelve hG hNo14 hAI hLocal hA12
      have hMark := noP_marked_non_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
        hAI hu hu8 huA hFloor
      change 84 + U.card + _ + _ + _ ≤ 5 * A.card + 26 + 2 * (A ∩ U).card at hMark
      rw [hEmpty, card_empty] at hMark
      omega
    · obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hAI hLocal
      have hJ13 : J.card = 13 := by rw [hStep.size, hA12]
      let hChain : EnlargementChain A J 1 := .step hStep.size hStep.lost (.refl J)
      have hGain := (enlargement_chain_bounds hChain).2.2
      have hSub : J ∩ U ⊆ J \ A := by
        intro x hx
        obtain ⟨hxJ, hxU⟩ := mem_inter.mp hx
        refine mem_sdiff.mpr ⟨hxJ, ?_⟩
        intro hxA
        have hxEmpty : x ∈ A ∩ U := mem_inter.mpr ⟨hxA,hxU⟩
        rw [hEmpty] at hxEmpty
        exact notMem_empty _ hxEmpty
      have hK := card_le_card hSub
      have hCap := noP_maximum_low_excess_budget hG hNo14 hH hLow hSpokes hAlpha hP hJ hJ13
      change 4 + U.card + _ + _ ≤ 2 * (J ∩ U).card at hCap
      omega
  obtain ⟨v,hv⟩ := hvExists
  obtain ⟨hvA,hvU⟩ := mem_inter.mp hv
  obtain ⟨hvH,hv8⟩ := mem_filter.mp hvU
  have huv : Bare G u v := (mem_filter.mp hvA).2
  have hvu : Bare G v u :=
    ⟨huv.1.symm, fun ⟨z,hzv,hzu⟩ => huv.2 ⟨z,hzu,hzv⟩⟩
  obtain ⟨J,hJ,hLocal,huJ,hvJ,hn10,hn13,htJ,hrJ⟩ :=
    noP_eight_spoke_cone_terminal_keeps_high hG hNo14 hH hLow hSpokes hAlpha hP hvH hv8 hu hvu.1
  let S := J ∩ H
  let k := (J ∩ U).card
  let r := bareContacts G (J \ H) v
  have hSsub : S ⊆ H \ A := by
    intro x hx
    obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
    refine mem_sdiff.mpr ⟨hxH, ?_⟩
    intro hxA
    have hEdge := (mem_filter.mp hxA).2.1
    exact hJ huJ hxJ hEdge.ne hEdge
  have hWidth : S.card ≤ c + 1 := by
    have hLe := card_le_card hSsub
    have hPart := card_sdiff_add_card_inter H A
    rw [inter_comm H A] at hPart
    omega
  have hSubset : insert u (J ∩ U) ⊆ S := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact mem_inter.mpr ⟨huJ,hu⟩
    · exact mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hNot : u ∉ J ∩ U := fun h => huU (mem_inter.mp h).2
  have hk : k + 1 ≤ S.card := by
    have h := card_le_card hSubset
    rw [card_insert_of_notMem hNot] at h
    exact h
  have hδ : 7 - c ≤ ∑ x ∈ S, (7 - spokes G H x) :=
    single_le_sum (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨huJ,hu⟩)
  have hMarked (f : ℕ) (hf : f ≤ effective G J) :
      f + U.card + r + (7 - c) ≤ 5 * J.card + 27 + 2 * k := by
    have h := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP
      hJ hvH hv8 hvJ hf
    change f + U.card + r + (∑ x ∈ S, (7 - spokes G H x)) + _ ≤
      5 * J.card + 27 + 2 * k at h
    omega
  change 17 ≤ J.card + r at hrJ
  change S.card + 17 ≤ 2 * J.card at htJ
  have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 12 := by
    have hLe := (bare_degree_le_independence_number G x).trans_eq hAlpha
    have hNe := noP_bare_grade_ne_thirteen hG hNo14 hH hLow hSpokes hAlpha hP hx
    omega
  have hNine (x : Fin 67) (hx : x ∈ J ∩ U) : bareDegree G x ≤ 9 := by
    obtain ⟨hxH,hx8⟩ := mem_filter.mp (mem_inter.mp hx).2
    exact noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP hxH hx8
  have hUSub : J ∩ U ⊆ S := fun x hx =>
    mem_inter.mpr ⟨(mem_inter.mp hx).1,(mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hHighRaw : (∑ x ∈ S, bareDegree G x) + 3 * k ≤ 12 * S.card := by
    have hN := sum_le_sum hNine
    have hRest := sum_le_sum (s := S \ (J ∩ U))
      (fun x hx => hGrade x (mem_inter.mp (mem_sdiff.mp hx).1).2)
    rw [sum_const, smul_eq_mul] at hN hRest
    have hRaw := sum_sdiff (f := bareDegree G) hUSub
    have hPart := card_sdiff_add_card_inter S (J ∩ U)
    have hEq := inter_eq_right.mpr hUSub
    rw [hEq] at hPart
    change _ ≤ k * 9 at hN
    change (S \ (J ∩ U)).card + k = S.card at hPart
    omega
  have hLowSum := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLowSum
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hRaw
  have hRank : J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    have hm := hMarked 63 hf
    have he := cone_terminal_raw_ge_floor_add_retained hJ hvJ (mem_inter.mpr ⟨huJ,hu⟩) hvu hf
    change 63 + (r - 1) ≤ ∑ x ∈ J, bareDegree G x at he
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have hm := hMarked 74 hf
    have he := cone_terminal_raw_ge_floor_add_retained hJ hvJ (mem_inter.mpr ⟨huJ,hu⟩) hvu hf
    change 74 + (r - 1) ≤ ∑ x ∈ J, bareDegree G x at he
    omega
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    have := hMarked 84 hf
    omega
  · have hw := noP_width_ge_seven hG hNo14 hH hLow hSpokes hAlpha hP hJ h
    change 7 ≤ S.card at hw
    omega

open Classical in
theorem noP_bare_grade_ne_twelve_of_eight_spoke_count_ge_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 8 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≠ 12 :=
  noP_bare_grade_ne_twelve_of_eight_spoke_count_ge_seven
    hG hNo14 hH hLow hSpokes hAlpha hP (by omega) hu

open Classical in
theorem noP_bare_grade_ne_twelve_of_nine_eight_spoke_highs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : 9 ≤ (H.filter (fun y => spokes G H y = 8)).card)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u ≠ 12 :=
  noP_bare_grade_ne_twelve_of_eight_spoke_count_ge_eight
    hG hNo14 hH hLow hSpokes hAlpha hP (by omega) hu

#print axioms noP_bare_grade_ne_twelve_of_eight_spoke_count_ge_seven
#print axioms noP_bare_grade_ne_twelve_of_eight_spoke_count_ge_eight
#print axioms noP_bare_grade_ne_twelve_of_nine_eight_spoke_highs

end Erdos151.Order67.ThirteenHighThirteen
