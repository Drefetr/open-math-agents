import Order67ThirteenHighTwelveElevenZero
import Order67ThirteenHighTwelveMaximumProfile

/-! Crossing structure around an (11,0) high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- An (11,0) high has one exceptional high outside its bare row and itself. -/
theorem rank_twelve_eleven_zero_unique_exceptional_high
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (hH : H.card = 13) (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0) :
    ∃ w ∈ H, w ≠ u ∧ ¬ Bare G u w ∧ ∀ x ∈ H, x ≠ u → x ≠ w → Bare G u x := by
  classical
  let B := bareRow G u
  have huB : u ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hWidth : (B ∩ H).card = 11 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  let E := H \ B
  have hE2 : E.card = 2 := by
    have h := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at h
    change (H \ B).card = 2
    omega
  have huE : u ∈ E := mem_sdiff.mpr ⟨huH, huB⟩
  have hErase : (E.erase u).card = 1 := by rw [card_erase_of_mem huE, hE2]
  obtain ⟨w, hw⟩ := card_pos.mp (by omega : 0 < (E.erase u).card)
  have hwu : w ≠ u := (mem_erase.mp hw).1
  have hwE := (mem_erase.mp hw).2
  have hPair : E = {u, w} := by
    have hSub : ({u, w} : Finset (Fin 67)) ⊆ E := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact huE
      · exact hwE
    have hCard : ({u, w} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hwu]
    symm
    apply eq_of_subset_of_card_le hSub
    omega
  have hwH := (mem_sdiff.mp hwE).1
  have hwNot : ¬ Bare G u w := fun huw => (mem_sdiff.mp hwE).2 (mem_filter.mpr ⟨mem_univ _, huw⟩)
  refine ⟨w, hwH, hwu, hwNot, ?_⟩
  intro x hx hxu hxw
  have hxB : x ∈ B := by
    by_contra hxB
    have hxE : x ∈ E := mem_sdiff.mpr ⟨hx, hxB⟩
    rw [hPair] at hxE
    simp only [mem_insert, mem_singleton] at hxE
    rcases hxE with e | e
    · exact hxu e
    · exact hxw e
  exact (mem_filter.mp hxB).2

open Classical in
/-- If both the hub and its exceptional high are omitted, the effective
sum is bounded by 5n + 2t + 4. -/
theorem rank_twelve_eleven_zero_two_omitted_effective_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0)
    (hwH : w ∈ H) (hwu : w ≠ u)
    (hLeaf : ∀ x ∈ H, x ≠ u → x ≠ w → Bare G u x)
    (hI : G.IsIndepSet I) (huI : u ∉ I) (hwI : w ∉ I) :
    effective G I ≤ 5 * I.card + 2 * (I ∩ H).card + 4 := by
  classical
  let S := I ∩ H
  let Y := H \ I
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hSelectedB : S ⊆ B := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxu : x ≠ u := fun e => huI (e ▸ hxI)
    have hxw : x ≠ w := fun e => hwI (e ▸ hxI)
    exact mem_filter.mpr ⟨mem_univ _, hLeaf x hxH hxu hxw⟩
  have hCap := effective_sum_le_capped_high_contacts (H := H) hI
  change effective G I ≤ (∑ x ∈ I \ H, bareDegree G x) +
    (∑ x ∈ S, spokes G H x) + ∑ y ∈ Y, min (bareContacts G S y) 2 at hCap
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hHigh := sum_le_sum (s := S) (fun x hx => hSpokes x (mem_inter.mp hx).2)
  rw [sum_const, smul_eq_mul] at hHigh
  have hAt (y : Fin 67) (hy : y ∈ Y) :
      min (bareContacts G S y) 2 ≤ if y ∈ ({u, w} : Finset (Fin 67)) then 2 else 0 := by
    by_cases hyPair : y ∈ ({u, w} : Finset (Fin 67))
    · simp [hyPair]
    · have hyu : y ≠ u := fun e => hyPair (by simp [e])
      have hyw : y ≠ w := fun e => hyPair (by simp [e])
      have hyB : y ∈ B := mem_filter.mpr ⟨mem_univ _, hLeaf y (mem_sdiff.mp hy).1 hyu hyw⟩
      have hZero : bareContacts G S y = 0 := by
        unfold bareContacts
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxS := (mem_filter.mp hx).1
        have hyx := (mem_filter.mp hx).2.1
        exact hB hyB (hSelectedB hxS) hyx.ne hyx
      simp [hyPair, hZero]
  have hSum := sum_le_sum hAt
  rw [← sum_filter, sum_const, smul_eq_mul] at hSum
  have hPairCard : (Y.filter fun y => y ∈ ({u, w} : Finset (Fin 67))).card ≤ 2 := by
    have h := card_le_card (show Y.filter (fun y => y ∈ ({u, w} : Finset (Fin 67))) ⊆ {u, w} from
      fun y hy => (mem_filter.mp hy).2)
    simp [Ne.symm hwu] at h
    simpa only [mem_insert, mem_singleton] using h
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  change effective G I ≤ 5 * I.card + 2 * S.card + 4
  omega

open Classical in
/-- If the exceptional high is selected and the hub omitted, only the hub and
the exceptional high can carry high crossings. -/
theorem rank_twelve_eleven_zero_exception_selected_effective_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hwH : w ∈ H) (hwu : w ≠ u)
    (hLeaf : ∀ x ∈ H, x ≠ u → x ≠ w → Bare G u x)
    (hI : G.IsIndepSet I) (huI : u ∉ I) (hwI : w ∈ I) :
    effective G I + 7 ≤ 5 * I.card + 2 * (I ∩ H).card + 2 + bareDegree G w := by
  classical
  let S := I ∩ H
  let Y := H \ I
  let B := bareRow G u
  have hwS : w ∈ S := mem_inter.mpr ⟨hwI, hwH⟩
  have huY : u ∈ Y := mem_sdiff.mpr ⟨huH, huI⟩
  have hB : G.IsIndepSet B := bare_row_independent u
  have hCap := effective_sum_le_capped_high_contacts (H := H) hI
  change effective G I ≤ (∑ x ∈ I \ H, bareDegree G x) +
    (∑ x ∈ S, spokes G H x) + ∑ y ∈ Y, min (bareContacts G S y) 2 at hCap
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hRest := sum_le_sum (s := S.erase w) (fun x hx => hSpokes x (mem_inter.mp (mem_of_mem_erase hx)).2)
  rw [sum_const, smul_eq_mul] at hRest
  have hEraseCard := card_erase_add_one hwS
  have hSpokeSplit := sum_erase_add S (fun x => spokes G H x) hwS
  have hHigh : (∑ x ∈ S, spokes G H x) + 7 ≤ S.card * 7 + spokes G H w := by omega
  have hAt (y : Fin 67) (hy : y ∈ Y.erase u) :
      min (bareContacts G S y) 2 ≤ if Bare G w y then 1 else 0 := by
    have hyu := (mem_erase.mp hy).1
    have hyY := (mem_erase.mp hy).2
    have hyw : y ≠ w := fun e => (mem_sdiff.mp hyY).2 (e ▸ hwI)
    have hyB : y ∈ B := mem_filter.mpr ⟨mem_univ _, hLeaf y (mem_sdiff.mp hyY).1 hyu hyw⟩
    have hSub : S.filter (Bare G y) ⊆ {w} := by
      intro x hx
      have hxS := (mem_filter.mp hx).1
      have hyx := (mem_filter.mp hx).2
      by_cases hxw : x = w
      · simpa [hxw]
      · have hxu : x ≠ u := fun e => huI (e ▸ (mem_inter.mp hxS).1)
        have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hLeaf x (mem_inter.mp hxS).2 hxu hxw⟩
        exact (hB hyB hxB hyx.1.ne hyx.1).elim
    by_cases hwy : Bare G w y
    · have h := card_le_card hSub
      change (S.filter (Bare G y)).card ≤ 1 at h
      simp only [if_pos hwy]
      change min ((S.filter (Bare G y)).card) 2 ≤ 1
      omega
    · have hZero : bareContacts G S y = 0 := by
        unfold bareContacts
        apply card_eq_zero.mpr
        apply eq_empty_iff_forall_notMem.mpr
        intro x hx
        have hxw : x = w := by simpa using hSub hx
        subst x
        have hyw' := (mem_filter.mp hx).2
        exact hwy ⟨hyw'.1.symm, fun ⟨z, hwz, hyz⟩ => hyw'.2 ⟨z, hyz, hwz⟩⟩
      simp [hwy, hZero]
  have hSum := sum_le_sum hAt
  rw [← sum_filter, sum_const, smul_eq_mul, mul_one] at hSum
  change (∑ y ∈ Y.erase u, min (bareContacts G S y) 2) ≤ ((Y.erase u).filter (Bare G w)).card at hSum
  have hSub : (Y.erase u).filter (Bare G w) ⊆ H.filter (Bare G w) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_of_mem_erase (mem_filter.mp hx).1)).1, (mem_filter.mp hx).2⟩
  have hOut := card_le_card hSub
  change _ ≤ bareContacts G H w at hOut
  have hSplit := sum_erase_add Y (fun y => min (bareContacts G S y) 2) huY
  have hCenter : min (bareContacts G S u) 2 ≤ 2 := min_le_right _ _
  have hCross : (∑ y ∈ Y, min (bareContacts G S y) 2) ≤ 2 + bareContacts G H w := by omega
  have hCut := (bare_row_cut (G := G) (H := H) w).1
  have hCut2 := (bare_row_cut (G := G) (H := H) w).2
  change (bareRow G w ∩ H).card + spokes G H w = bareDegree G w at hCut
  change (bareRow G w ∩ H).card = bareContacts G H w at hCut2
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  change effective G I + 7 ≤ 5 * I.card + 2 * S.card + 2 + bareDegree G w
  omega

open Classical in
/-- Every maximum twelve-set has at least ten highs in the (11,0) branch. -/
theorem rank_twelve_eleven_zero_maximum_width_ge_ten
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) : 10 ≤ (I ∩ H).card := by
  classical
  obtain ⟨w, hwH, hwu, hwNot, hLeaf⟩ := rank_twelve_eleven_zero_unique_exceptional_high hH huH hu11 hu0
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  by_cases huI : u ∈ I
  · have hWidth := rank_twelve_eleven_zero_containing_set_width_le_two hH huH hu11 hu0 hI huI
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 11)
      (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
    have hCards := card_sdiff_add_card_inter I H
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    omega
  · by_cases hwI : w ∈ I
    · have hCap := rank_twelve_eleven_zero_exception_selected_effective_cap c hSpokes huH hwH hwu hLeaf hI huI hwI
      have hwProfile := rank_twelve_maximum_selected_high_profile c hH hAlpha hSpokes hI hI12 w
        (mem_inter.mpr ⟨hwI, hwH⟩)
      omega
    · have hCap := rank_twelve_eleven_zero_two_omitted_effective_cap c hH hSpokes huH hu11 hu0 hwH hwu hLeaf hI huI hwI
      omega

open Classical in
/-- An (11,0) hub excludes every independent eleven-set of high width at most six. -/
theorem rank_twelve_eleven_zero_no_eleven_width_six
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (hI11 : I.card = 11) (hWidth : (I ∩ H).card ≤ 6) : False := by
  obtain ⟨w, hwH, hwu, hwNot, hLeaf⟩ := rank_twelve_eleven_zero_unique_exceptional_high hH huH hu11 hu0
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ12 : J.card = 12 := by rw [hStep.size, hI11]
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hWidthJ := enlargement_chain_high_count (H := H) hChain
    have hMin := rank_twelve_eleven_zero_maximum_width_ge_ten c hH hAlpha hSpokes huH hu11 hu0 hJ hJ12
    omega
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  by_cases huI : u ∈ I
  · have hSmall := rank_twelve_eleven_zero_containing_set_width_le_two hH huH hu11 hu0 hI huI
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 11)
      (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
    have hCards := card_sdiff_add_card_inter I H
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
    omega
  · by_cases hwI : w ∈ I
    · have hCap := rank_twelve_eleven_zero_exception_selected_effective_cap c hSpokes huH hwH hwu hLeaf hI huI hwI
      have hwCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
      omega
    · have hCap := rank_twelve_eleven_zero_two_omitted_effective_cap c hH hSpokes huH hu11 hu0 hwH hwu hLeaf hI huI hwI
      omega

open Classical in
/-- When the exceptional high is selected and the hub omitted, the raw sum is
at most 5n + 3t + 3. -/
theorem rank_twelve_eleven_zero_exception_selected_raw_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u w : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0)
    (hwH : w ∈ H) (hLeaf : ∀ x ∈ H, x ≠ u → x ≠ w → Bare G u x)
    (huI : u ∉ I) (hwI : w ∈ I) :
    (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 3 * (I ∩ H).card + 3 := by
  classical
  let S := I ∩ H
  have hwS : w ∈ S := mem_inter.mpr ⟨hwI, hwH⟩
  have hEach : ∀ x ∈ S, bareDegree G x ≤ 8 + (if x = w then 3 else 0) := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    by_cases hxw : x = w
    · subst x
      have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
      simp only [ite_true]
      omega
    · have hxu : x ≠ u := fun e => huI (e ▸ (mem_inter.mp hx).1)
      have h := rank_twelve_eleven_zero_neighbor_grade_le_eight c hH hAlpha hSpokes huH hu11 hu0 hxH
        (hLeaf x hxH hxu hxw)
      simp only [if_neg hxw, add_zero]
      exact h
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hIte : (∑ x ∈ S, (if x = w then 3 else 0 : ℕ)) = 3 := by simp [hwS]
  rw [hIte] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  change (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 3 * S.card + 3
  omega

open Classical in
/-- An (11,0) hub excludes every independent ten-set with at most four highs
and at least five total bare contacts to an omitted center. -/
theorem rank_twelve_eleven_zero_no_ten_width_four_retaining_five
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hWidth : (I ∩ H).card ≤ 4)
    (hvI : v ∉ I) (hRet : 5 ≤ bareContacts G I v) : False := by
  obtain ⟨w, hwH, hwu, hwNot, hLeaf⟩ := rank_twelve_eleven_zero_unique_exceptional_high hH huH hu11 hu0
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ11 : J.card = 11 := by rw [hStep.size, hI10]
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hWidthJ := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_eleven_zero_no_eleven_width_six c hH hAlpha hSpokes huH hu11 hu0 hJ hJ11 (by omega)
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hEx : 3 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  by_cases huI : u ∈ I
  · have hSmall := rank_twelve_eleven_zero_containing_set_width_le_two hH huH hu11 hu0 hI huI
    have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 11)
      (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
    have hCards := card_sdiff_add_card_inter I H
    omega
  · by_cases hwI : w ∈ I
    · have hCap := rank_twelve_eleven_zero_exception_selected_effective_cap c hSpokes huH hwH hwu hLeaf hI huI hwI
      have hwCap := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hwH
      have hRawCap := rank_twelve_eleven_zero_exception_selected_raw_cap c hH hAlpha hSpokes huH hu11 hu0 hwH hLeaf huI hwI
      omega
    · have hCap := rank_twelve_eleven_zero_two_omitted_effective_cap c hH hSpokes huH hu11 hu0 hwH hwu hLeaf hI huI hwI
      omega

open Classical in
/-- An (11,0) hub excludes any independent nine-set with at most two highs
that retains eight total bare contacts to an omitted center. -/
theorem rank_twelve_eleven_zero_no_nine_width_two_retaining_eight
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card ≤ 2)
    (hvI : v ∉ I) (hRet : 8 ≤ bareContacts G I v) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
    have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := ∅) v hStep
    simp only [sdiff_empty] at hDrop
    have hJRet : 5 ≤ bareContacts G J v := by omega
    have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts (H := ∅) hJ
      (by simpa only [sdiff_empty] using (show 0 < bareContacts G J v by omega))
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_eleven_zero_no_ten_width_four_retaining_five c hH hAlpha hSpokes
      huH hu11 hu0 hJ hJ10 (by omega) hvJ hJRet
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hEx : 6 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 11)
    (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
  have hCards := card_sdiff_add_card_inter I H
  omega

#print axioms rank_twelve_eleven_zero_no_nine_width_two_retaining_eight
#print axioms rank_twelve_eleven_zero_no_ten_width_four_retaining_five
#print axioms rank_twelve_eleven_zero_exception_selected_raw_cap
#print axioms rank_twelve_eleven_zero_maximum_width_ge_ten
#print axioms rank_twelve_eleven_zero_no_eleven_width_six
#print axioms rank_twelve_eleven_zero_exception_selected_effective_cap
#print axioms rank_twelve_eleven_zero_two_omitted_effective_cap
#print axioms rank_twelve_eleven_zero_unique_exceptional_high
end Erdos151.Order67
