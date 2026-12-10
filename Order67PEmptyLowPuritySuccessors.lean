import Order67PEmptyMarkedUBudget
import Order67ThirteenHighThirteenPEmptyRetention

/-! Local successor exclusions for the eight-spoke low-purity route. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open TwelveHighUpper (eightTenHighs)

open Classical in
/-- Raw degrees with the exact selected-U discount and selected-X deficit. -/
theorem noP_raw_sum_selected_U_discount
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) :
    let U := H.filter fun y => spokes G H y = 8
    (∑ v ∈ I, bareDegree G v) + (I ∩ U).card ≤
      5 * I.card + 5 * (I ∩ H).card + ∑ v ∈ I ∩ H, (7 - spokes G H v) := by
  classical
  let U := H.filter fun y => spokes G H y = 8
  let S := I ∩ H
  have hHigh : (∑ v ∈ S, (bareDegree G v + if v ∈ U then 1 else 0)) ≤
      ∑ v ∈ S, (10 + (7 - spokes G H v)) := by
    apply sum_le_sum
    intro v hv
    have hvH := (mem_inter.mp hv).2
    have hsum := noP_grade_add_spokes_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hP hvH
    have hsp := hSpokes v hvH
    by_cases hvU : v ∈ U
    · have hv8 := (mem_filter.mp hvU).2
      simp only [if_pos hvU]
      omega
    · simp only [if_neg hvU]
      omega
  rw [sum_add_distrib, sum_add_distrib] at hHigh
  have hSelected : (S.filter fun x => x ∈ U) = I ∩ U := by
    ext x
    simp only [S, U, mem_filter, mem_inter]
    tauto
  rw [← sum_filter, hSelected] at hHigh
  simp only [sum_const, smul_eq_mul, mul_one] at hHigh
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 5 * (I \ H).card := by
    have h := sum_le_sum (s := I \ H) (fun v hv => hLow v (mem_sdiff.mp hv).2)
    simpa [Nat.mul_comm] using h
  have hPart := sum_sdiff (f := fun v => bareDegree G v) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ v ∈ I \ H, bareDegree G v) + (∑ v ∈ S, bareDegree G v) = (∑ v ∈ I, bareDegree G v) at hPart
  have hc := card_sdiff_add_card_inter I H
  change (I \ H).card + S.card = I.card at hc
  change (∑ v ∈ I, bareDegree G v) + (I ∩ U).card ≤
      5 * I.card + 5 * S.card + ∑ v ∈ S, (7 - spokes G H v)
  omega

/-- The marked low-contact centre contributes its excess to the raw sum. -/
theorem raw_sum_ge_floor_add_center_excess
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {u : Fin 67} {floor : ℕ}
    (hI : G.IsIndepSet I) (huI : u ∉ I) (hFloor : floor ≤ effective G I) :
    floor + (bareContacts G I u - 2) ≤ ∑ v ∈ I, bareDegree G v := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hu : u ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ _, huI⟩
  have hTerm := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) hu
  change (∑ v ∈ I, bareDegree G v) = effective G I +
    ∑ v ∈ univ \ I, (bareContacts G I v - 2) at hRaw
  omega

open Classical in
/-- Each of the three local successor profiles in the a≥9 purity route is impossible. -/
theorem noP_eight_spoke_local_successor_excluded
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hA : 9 ≤ (H.filter fun x => spokes G H x = 8).card)
    (hProfile : (I.card = 10 ∧ (I ∩ H).card ≤ 2 ∧ 7 ≤ bareContacts G (I \ H) u) ∨
      (I.card = 11 ∧ (I ∩ H).card ≤ 4 ∧ 6 ≤ bareContacts G (I \ H) u) ∨
      (I.card = 12 ∧ (I ∩ H).card ≤ 6 ∧ 5 ≤ bareContacts G (I \ H) u)) : False := by
  let U := H.filter fun x => spokes G H x = 8
  let k := (I ∩ U).card
  let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
  have hk : k ≤ (I ∩ H).card := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hLowCont : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hRaw := noP_raw_sum_selected_U_discount (I := I) hG hNo14 hH hLow hSpokes hAlpha hP
  change (∑ v ∈ I, bareDegree G v) + k ≤ 5 * I.card + 5 * (I ∩ H).card + δ at hRaw
  rcases hProfile with ⟨hSize, hWidth, hRet⟩ | ⟨hSize, hWidth, hRet⟩ | ⟨hSize, hWidth, hRet⟩
  · have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten hG hNo14 hI hLocal hSize
    have hMark := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hI huH hu8 huI hFloor
    change 63 + U.card + bareContacts G (I \ H) u + δ + _ ≤ 5 * I.card + 27 + 2 * k at hMark
    have hLower := raw_sum_ge_floor_add_center_excess hI huI hFloor
    change 9 ≤ U.card at hA
    omega
  · have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven hG hNo14 hI hLocal hSize
    have hMark := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hI huH hu8 huI hFloor
    change 74 + U.card + bareContacts G (I \ H) u + δ + _ ≤ 5 * I.card + 27 + 2 * k at hMark
    have hLower := raw_sum_ge_floor_add_center_excess hI huI hFloor
    change 9 ≤ U.card at hA
    omega
  · have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve hG hNo14 hI hLocal hSize
    have hMark := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hI huH hu8 huI hFloor
    change 84 + U.card + bareContacts G (I \ H) u + δ + _ ≤ 5 * I.card + 27 + 2 * k at hMark
    have hLower := raw_sum_ge_floor_add_center_excess hI huI hFloor
    change 9 ≤ U.card at hA
    omega

open Classical in
/-- The only maximum-set profile left by the low-purity enlargement route.
All inequalities are equalities; in particular the centre has exactly four contacts. -/
theorem noP_low_purity_maximum_successor_survivor
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hA : 9 ≤ (H.filter fun x => spokes G H x = 8).card)
    (hSize : I.card = 13) (hWidth : (I ∩ H).card ≤ 8)
    (hRet : 4 ≤ bareContacts G (I \ H) u) :
    let U := H.filter fun x => spokes G H x = 8
    U.card = 9 ∧ (I ∩ U).card = 8 ∧ (I ∩ H).card = 8 ∧
      bareContacts G (I \ H) u = 4 ∧ bareContacts G I u = 4 ∧
      (∑ x ∈ I ∩ H, (7 - spokes G H x)) = 0 ∧
      effective G I = 95 ∧ (∑ v ∈ I, bareDegree G v) = 97 := by
  let U := H.filter fun x => spokes G H x = 8
  let k := (I ∩ U).card
  let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
  have hk : k ≤ (I ∩ H).card := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩
  have hLowCont : bareContacts G (I \ H) u ≤ bareContacts G I u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hFloor : 95 ≤ effective G I := effective_floor_at_independent_thirteen hNo14 hI hSize
  have hMark := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes hAlpha hP hI huH hu8 huI hFloor
  change 95 + U.card + bareContacts G (I \ H) u + δ + _ ≤ 5 * I.card + 27 + 2 * k at hMark
  have hRaw := noP_raw_sum_selected_U_discount (I := I) hG hNo14 hH hLow hSpokes hAlpha hP
  change (∑ v ∈ I, bareDegree G v) + k ≤ 5 * I.card + 5 * (I ∩ H).card + δ at hRaw
  have hLower := raw_sum_ge_floor_add_center_excess hI huI hFloor
  have hLowerEff := raw_sum_ge_floor_add_center_excess hI huI (le_refl (effective G I))
  change 9 ≤ U.card at hA
  change U.card = 9 ∧ k = 8 ∧ (I ∩ H).card = 8 ∧
      bareContacts G (I \ H) u = 4 ∧ bareContacts G I u = 4 ∧ δ = 0 ∧
      effective G I = 95 ∧ (∑ v ∈ I, bareDegree G v) = 97
  omega

open Classical in
/-- A low independent nine retaining eight spokes forces the precise maximum
survivor, so in particular it is impossible for ten or more eight-spoke highs. -/
theorem noP_low_nine_retaining_eight_terminal
    {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)} {u : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (hAind : G.IsIndepSet A) (hA9 : A.card = 9)
    (hALow : A ⊆ ElevenHighThirteen.lows H)
    (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hMany : 9 ≤ (H.filter fun x => spokes G H x = 8).card)
    (hRet : 8 ≤ bareContacts G A u) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 13 ∧ (I ∩ H).card = 8 ∧
      bareContacts G (I \ H) u = 4 ∧
      (H.filter fun x => spokes G H x = 8).card = 9 := by
  classical
  have hANonlocal : ¬ OrdinaryLocal G A := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine hG hNo14 hAind hLocal hA9
    have hRaw := bareDegree_sum_eq_effective_add_excess hAind
    have hEach : ∀ v ∈ A, bareDegree G v ≤ 5 :=
      fun v hv => hLow v (mem_sdiff.mp (hALow hv)).2
    have hUpper := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hA9] at hUpper
    change (∑ v ∈ A, bareDegree G v) = effective G A + _ at hRaw
    change 52 ≤ effective G A at hFloor
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ := exists_ordinary_local_after_enlargements hAind
  have hSize := (enlargement_chain_bounds hChain).1
  have hm : 1 ≤ m := by
    by_contra hn
    have hm0 : m = 0 := by omega
    subst m
    have hEq : I = A := by
      have hLost := (enlargement_chain_bounds hChain).2
      have hIA : I \ A = ∅ := card_eq_zero.mp (by omega)
      have hAI : A \ I = ∅ := card_eq_zero.mp (by omega)
      exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp hIA) (sdiff_eq_empty_iff_subset.mp hAI)
    exact hANonlocal (hEq ▸ hLocal)
  have hTop : I.card ≤ 13 := hI.card_le_indepNum.trans (le_of_eq hAlpha)
  have hHighZero : A ∩ H = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    exact (mem_sdiff.mp (hALow (mem_inter.mp hx).1)).2 (mem_inter.mp hx).2
  have hWidth := enlargement_chain_high_count (H := H) hChain
  rw [hHighZero, card_empty, zero_add] at hWidth
  let C := A.filter (Bare G u)
  have hCcard : 8 ≤ C.card := hRet
  have hRetain := enlargement_chain_retains_lows hChain (empty_subset A)
    (show C ⊆ A from filter_subset _ _) (by simp)
  have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
    intro x hx
    have hxC := (mem_inter.mp hx).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hx).2,
      (mem_sdiff.mp (hALow (mem_filter.mp hxC).1)).2⟩, (mem_filter.mp hxC).2⟩
  have hKeep : 8 - m ≤ bareContacts G (I \ H) u := by
    have h := (card_le_card hSub)
    change (C ∩ I).card ≤ bareContacts G (I \ H) u at h
    simpa only [empty_sdiff, card_empty, Nat.sub_zero] using (show 8 - m ≤ bareContacts G (I \ H) u by omega)
  have huI : u ∉ I := by
    have hp : 0 < bareContacts G (I \ H) u := by omega
    exact TwelveHighUpper.omitted_of_positive_low_contacts hI hp
  have hRank : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hRank with hs | hs | hs | hs
  · exact (noP_eight_spoke_local_successor_excluded hG hNo14 hH hLow hSpokes hAlpha hP hI hLocal
      huH hu8 huI hMany (Or.inl ⟨hs, by omega, by omega⟩)).elim
  · exact (noP_eight_spoke_local_successor_excluded hG hNo14 hH hLow hSpokes hAlpha hP hI hLocal
      huH hu8 huI hMany (Or.inr (Or.inl ⟨hs, by omega, by omega⟩))).elim
  · exact (noP_eight_spoke_local_successor_excluded hG hNo14 hH hLow hSpokes hAlpha hP hI hLocal
      huH hu8 huI hMany (Or.inr (Or.inr ⟨hs, by omega, by omega⟩))).elim
  · have hS := noP_low_purity_maximum_successor_survivor hG hNo14 hH hLow hSpokes hAlpha hP
      hI huH hu8 huI hMany hs (by omega) (by omega)
    exact ⟨I, hI, hs, hS.2.2.1, hS.2.2.2.1, hS.1⟩

open Classical in
/-- With at least ten eight-spoke highs, each such high has only bare low edges. -/
theorem noP_ten_eight_spoke_low_purity
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u y : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hMany : 10 ≤ (H.filter fun x => spokes G H x = 8).card)
    (hyH : y ∉ H) (huy : G.Adj u y) : Bare G u y := by
  classical
  by_contra hNot
  let C := (ElevenHighThirteen.lows H).filter (Bare G u)
  let A := insert y C
  have hCcard : C.card = 8 := by
    simpa [C, spokes, ElevenHighThirteen.lows, bareContacts] using hu8
  have hyC : y ∉ C := fun hy => hNot (mem_filter.mp hy).2
  have hCind : G.IsIndepSet C := by
    simpa [C] using bareNeighbors_independent G (ElevenHighThirteen.lows H) u
  have hMiss : ∀ z ∈ C, ¬ G.Adj y z := by
    intro z hz hyz
    exact (mem_filter.mp hz).2.2 ⟨y, huy.symm, hyz⟩
  have hAind : G.IsIndepSet A := indep_insert_of_misses hCind hMiss
  have hA9 : A.card = 9 := by dsimp [A]; rw [card_insert_of_notMem hyC, hCcard]
  have hALow : A ⊆ ElevenHighThirteen.lows H := by
    apply insert_subset
    · exact mem_sdiff.mpr ⟨mem_univ _, hyH⟩
    · exact filter_subset _ _
  have hRet : 8 ≤ bareContacts G A u := by
    have hSub : C ⊆ A.filter (Bare G u) := by
      intro z hz
      exact mem_filter.mpr ⟨mem_insert_of_mem hz, (mem_filter.mp hz).2⟩
    have hc := card_le_card hSub
    change 8 ≤ (A.filter (Bare G u)).card
    omega
  obtain ⟨_, _, _, _, _, hNine⟩ := noP_low_nine_retaining_eight_terminal
    hG hNo14 hH hLow hSpokes hAlpha hP hAind hA9 hALow huH hu8 (by omega) hRet
  omega

open Classical in
/-- In the remaining a=9 equality profile, all outsider excess is at the
centre, so every other outsider has at most two bare contacts. -/
theorem noP_purity_survivor_other_outsider_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u z : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hA : 9 ≤ (H.filter fun x => spokes G H x = 8).card)
    (hSize : I.card = 13) (hWidth : (I ∩ H).card ≤ 8)
    (hRet : 4 ≤ bareContacts G (I \ H) u)
    (hzI : z ∉ I) (hzu : z ≠ u) : bareContacts G I z ≤ 2 := by
  have hS := noP_low_purity_maximum_successor_survivor hG hNo14 hH hLow hSpokes hAlpha hP
    hI huH hu8 huI hA hSize hWidth hRet
  have hCenter : bareContacts G I u = 4 := hS.2.2.2.2.1
  have hEff : effective G I = 95 := hS.2.2.2.2.2.2.1
  have hRaw : (∑ v ∈ I, bareDegree G v) = 97 := hS.2.2.2.2.2.2.2
  have hSplit := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I +
    ∑ v ∈ univ \ I, (bareContacts G I v - 2) at hSplit
  have hEx : (∑ v ∈ univ \ I, (bareContacts G I v - 2)) = bareContacts G I u - 2 := by omega
  exact bareContacts_le_two_of_concentrated_excess huI hzI hzu hEx

#print axioms noP_purity_survivor_other_outsider_cap
#print axioms noP_ten_eight_spoke_low_purity
#print axioms noP_low_nine_retaining_eight_terminal
#print axioms noP_low_purity_maximum_successor_survivor
#print axioms noP_raw_sum_selected_U_discount
#print axioms raw_sum_ge_floor_add_center_excess
#print axioms noP_eight_spoke_local_successor_excluded
end Erdos151.Order67.ThirteenHighThirteen
