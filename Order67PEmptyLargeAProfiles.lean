import Order67PEmptyLowPuritySuccessors
import Order67PEmptyGradeCaps

/-! The first local profile exclusion for the large eight-spoke class. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (spokes effective)
open Erdos151.Order67 (bareRemainingExcess)
open Erdos151.Order67.ManyHigh (spokeDeficit)
open Erdos151.Order67.TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- When at least eleven highs have eight low spokes, a local ten-set cannot
retain seven low spokes of an omitted eight-spoke centre with width at most 3. -/
theorem noP_large_eight_spoke_ten_profile_false
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hA : 11 ≤ (H.filter fun v => spokes G H v = 8).card)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    (hLocal : OrdinaryLocal G I)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hWidth : (I ∩ H).card ≤ 3)
    (hRetain : 7 ≤ bareContacts G (I \ H) u) : False := by
  let U := H.filter fun v => spokes G H v = 8
  let k := (I ∩ U).card
  let δ := ∑ v ∈ I ∩ H, (7 - spokes G H v)
  have hk : k ≤ 3 := by
    have hkWidth : k ≤ (I ∩ H).card := by
      apply card_le_card
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    omega
  have hFloor : 63 ≤ effective G I :=
    effective_floor_at_local_ten hG hNo14 hI hLocal hI10
  have hMarked := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes
    hAlpha hP hI huH hu8 huI hFloor
  have hMarked' : 63 + U.card + bareContacts G (I \ H) u + δ +
      bareRemainingExcess G H I u ≤ 5 * I.card + 27 + 2 * (I ∩ U).card := by
    simpa [U, δ] using hMarked
  have hUCount : 11 ≤ U.card := by simpa [U] using hA
  have hkLower : 2 ≤ k := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hRaw := noP_raw_sum_selected_U_discount (I := I)
    hG hNo14 hH hLow hSpokes hAlpha hP
  change (∑ v ∈ I, bareDegree G v) + k ≤
      5 * I.card + 5 * (I ∩ H).card + δ at hRaw
  have hCenterMono : bareContacts G (I \ H) u ≤ bareContacts G I u := by
    unfold bareContacts
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have hCenterExcess : 5 ≤ bareContacts G I u - 2 := by omega
  have hRawLower := raw_sum_ge_floor_add_center_excess hI huI hFloor
  have hRawLower' : 68 ≤ (∑ v ∈ I, bareDegree G v) := by omega
  have hDeltaUpper : δ ≤ 2 * k - 4 := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hRawUpper : (∑ v ∈ I, bareDegree G v) ≤ 65 + δ - k := by omega
  omega

#print axioms noP_large_eight_spoke_ten_profile_false

open Classical in
/-- At least eleven eight-spoke highs also exclude the local eleven-set
profile retaining six spokes of an omitted eight-spoke centre. -/
theorem noP_large_eight_spoke_eleven_profile_false
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hA : 11 ≤ (H.filter fun v => spokes G H v = 8).card)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI11 : I.card = 11)
    (hLocal : OrdinaryLocal G I)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hWidth : (I ∩ H).card ≤ 5)
    (hRetain : 6 ≤ bareContacts G (I \ H) u) : False := by
  let U := H.filter fun v => spokes G H v = 8
  let k := (I ∩ U).card
  let δ := ∑ v ∈ I ∩ H, (7 - spokes G H v)
  have hk : k ≤ 5 := by
    have hkWidth : k ≤ (I ∩ H).card := by
      apply card_le_card
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    omega
  have hFloor : 74 ≤ effective G I :=
    effective_floor_at_local_eleven hG hNo14 hI hLocal hI11
  have hMarked := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes
    hAlpha hP hI huH hu8 huI hFloor
  have hMark : 74 + U.card + bareContacts G (I \ H) u + δ +
      bareRemainingExcess G H I u ≤ 5 * I.card + 27 + 2 * k := by
    simpa [U, k, δ] using hMarked
  have hUCount : 11 ≤ U.card := by simpa [U] using hA
  have hCenterMono : bareContacts G (I \ H) u ≤ bareContacts G I u := by
    unfold bareContacts
    exact card_le_card (filter_subset_filter _ sdiff_subset)
  have hCenterExcess : 4 ≤ bareContacts G I u - 2 := by omega
  have hRawLower := raw_sum_ge_floor_add_center_excess hI huI hFloor
  have hRawLower' : 78 ≤ (∑ v ∈ I, bareDegree G v) := by omega
  have hRaw := noP_raw_sum_selected_U_discount (I := I)
    hG hNo14 hH hLow hSpokes hAlpha hP
  change (∑ v ∈ I, bareDegree G v) + k ≤
      5 * I.card + 5 * (I ∩ H).card + δ at hRaw
  have hDeltaUpper : δ ≤ 2 * k - 9 := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hRawUpper : (∑ v ∈ I, bareDegree G v) ≤ 71 + k := by omega
  omega

#print axioms noP_large_eight_spoke_eleven_profile_false

open Classical in
/-- The only local twelve-set profile with five retained spokes and width at
most seven has all seven selected highs in the eight-spoke class. -/
theorem noP_large_eight_spoke_twelve_profile_survivor
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hA : 11 ≤ (H.filter fun v => spokes G H v = 8).card)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hLocal : OrdinaryLocal G I)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hWidth : (I ∩ H).card ≤ 7)
    (hRetain : 5 ≤ bareContacts G (I \ H) u) :
    let U := H.filter fun v => spokes G H v = 8
    let k := (I ∩ U).card
    let δ := ∑ v ∈ I ∩ H, (7 - spokes G H v)
    k = 7 ∧ (I ∩ H).card = 7 ∧ δ + bareRemainingExcess G H I u ≤ 1 ∧
      bareContacts G (I \ H) u = 5 := by
  let U := H.filter fun v => spokes G H v = 8
  let k := (I ∩ U).card
  let δ := ∑ v ∈ I ∩ H, (7 - spokes G H v)
  have hk : k ≤ 7 := by
    have hkWidth : k ≤ (I ∩ H).card := by
      apply card_le_card
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    omega
  have hFloor : 84 ≤ effective G I :=
    effective_floor_at_local_twelve hG hNo14 hI hLocal hI12
  have hMarked := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes
    hAlpha hP hI huH hu8 huI hFloor
  have hMark : 84 + U.card + bareContacts G (I \ H) u + δ +
      bareRemainingExcess G H I u ≤ 5 * I.card + 27 + 2 * k := by
    simpa [U, k, δ] using hMarked
  have hUCount : 11 ≤ U.card := by simpa [U] using hA
  have hkLower : 7 ≤ k := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hkEq : k = 7 := by omega
  have hWidthEq : (I ∩ H).card = 7 := by
    have hkWidth : k ≤ (I ∩ H).card := by
      apply card_le_card
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    omega
  have hSlack : δ + bareRemainingExcess G H I u ≤ 1 := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hRetainedUpper : bareContacts G (I \ H) u ≤ 6 := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hLowCard : (I \ H).card = 5 := by
    have hPart := card_sdiff_add_card_inter I H
    rw [hI12, hWidthEq] at hPart
    omega
  have hCenterCard : bareContacts G (I \ H) u ≤ (I \ H).card := by
    unfold bareContacts
    exact card_le_card (filter_subset _ _)
  have hRetainedEq : bareContacts G (I \ H) u = 5 := by omega
  exact ⟨hkEq, hWidthEq, hSlack, hRetainedEq⟩

#print axioms noP_large_eight_spoke_twelve_profile_survivor

open Classical in
/-- A maximum thirteen-set retaining four spokes of an omitted eight-spoke
centre has a unique possible large-class profile. -/
theorem noP_large_eight_spoke_maximum_profile_survivor
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hA : 11 ≤ (H.filter fun v => spokes G H v = 8).card)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I)
    (hWidth : (I ∩ H).card ≤ 9)
    (hRetain : 4 ≤ bareContacts G (I \ H) u) :
    (H.filter fun v => spokes G H v = 8).card = 11 ∧
    (I ∩ H).card = 9 ∧
    (I ∩ H.filter fun v => spokes G H v = 8).card = 9 ∧
    bareContacts G (I \ H) u = 4 ∧
    (∑ v ∈ I ∩ H, (7 - spokes G H v)) = 0 ∧
    bareRemainingExcess G H I u = 0 := by
  let U := H.filter fun v => spokes G H v = 8
  let k := (I ∩ U).card
  let δ := ∑ v ∈ I ∩ H, (7 - spokes G H v)
  have hk : k ≤ 9 := by
    have hkWidth : k ≤ (I ∩ H).card := by
      apply card_le_card
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    omega
  have hFloor : 95 ≤ effective G I :=
    effective_floor_at_independent_thirteen hNo14 hI hI13
  have hMarked := noP_marked_eight_spoke_budget hG hNo14 hH hLow hSpokes
    hAlpha hP hI huH hu8 huI hFloor
  have hMark : 95 + U.card + bareContacts G (I \ H) u + δ +
      bareRemainingExcess G H I u ≤ 5 * I.card + 27 + 2 * k := by
    simpa [U, k, δ] using hMarked
  have hUCount : 11 ≤ U.card := by simpa [U] using hA
  have hkLower : 9 ≤ k := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hRexact : bareContacts G (I \ H) u = 4 := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hExact : U.card = 11 ∧ k = 9 ∧ δ = 0 ∧ bareRemainingExcess G H I u = 0 := by
    have hRem : 0 ≤ bareRemainingExcess G H I u := Nat.zero_le _
    omega
  have hWidthEq : (I ∩ H).card = 9 := by
    have hkWidth : k ≤ (I ∩ H).card := by
      apply card_le_card
      intro x hx
      exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    omega
  have hkIdentity : (I ∩ U).card = k := rfl
  change U.card = 11 ∧ (I ∩ H).card = 9 ∧ (I ∩ U).card = 9 ∧
    bareContacts G (I \ H) u = 4 ∧ δ = 0 ∧ bareRemainingExcess G H I u = 0
  exact ⟨hExact.1, hWidthEq, by omega, hRexact, hExact.2.2.1, hExact.2.2.2⟩

#print axioms noP_large_eight_spoke_maximum_profile_survivor

open Classical in
/-- A high with an ordinary edge to an eight-spoke high cannot have a different
spoke count when the eight-spoke class has size at least eleven. -/
theorem noP_large_eight_spoke_no_mixed_high_edge
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hA : 11 ≤ (H.filter fun v => spokes G H v = 8).card)
    {u v : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8)
    (hvH : v ∈ H) (huv : G.Adj u v)
    (hvNot8 : spokes G H v ≠ 8) : False := by
  let C := (univ \ H).filter (Bare G u)
  let Seed := insert v C
  have hA9 : 9 ≤ (H.filter fun y => spokes G H y = 8).card := by omega
  have hGrade := noP_grade_caps_of_nine_eight_spoke_highs
    hG hNo14 hH hLow hSpokes hAlpha hP hA9
  have hv11 : bareDegree G v ≤ 11 := hGrade.1 v hvH
  have hvNotC : v ∉ C := by
    intro hvC
    exact (mem_sdiff.mp (mem_filter.mp hvC).1).2 hvH
  have hCcard : C.card = 8 := by
    change bareContacts G (univ \ H) u = 8
    simpa [C, bareContacts] using hu8
  have hCind : G.IsIndepSet C := bareNeighbors_independent G (univ \ H) u
  have hMiss : ∀ x ∈ C, ¬ G.Adj v x := by
    intro x hx hAdj
    have hxBare := (mem_filter.mp hx).2
    exact hxBare.2 ⟨v, huv.symm, hAdj⟩
  have hSeed : G.IsIndepSet Seed := indep_insert_of_misses hCind hMiss
  have hSeed9 : Seed.card = 9 := by
    dsimp [Seed]
    rw [card_insert_of_notMem hvNotC, hCcard]
  have hSeedRaw : (∑ x ∈ Seed, bareDegree G x) ≤ 51 := by
    have hLowSum : (∑ x ∈ C, bareDegree G x) ≤ 5 * C.card := calc
      _ ≤ ∑ x ∈ C, 5 := by
        apply sum_le_sum
        intro x hx
        exact hLow x (mem_sdiff.mp (mem_filter.mp hx).1).2
      _ = 5 * C.card := by simp [Nat.mul_comm]
    rw [show Seed = insert v C from rfl, sum_insert hvNotC]
    rw [hCcard] at hLowSum
    omega
  have hSeedNonlocal : ¬ OrdinaryLocal G Seed := by
    intro hLocal
    have hFloor := effective_floor_at_local_nine hG hNo14 hSeed hLocal hSeed9
    have hRaw := bareDegree_sum_eq_effective_add_excess hSeed
    have hRawLe : effective G Seed ≤ ∑ x ∈ Seed, bareDegree G x := by
      rw [hRaw]
      omega
    omega
  obtain ⟨I, m, hI, hLocal, hChain⟩ :=
    exists_ordinary_local_after_enlargements hSeed
  have hChainSize := (enlargement_chain_bounds hChain).1
  have hTop : I.card ≤ 13 := hI.card_le_indepNum.trans (le_of_eq hAlpha)
  have hmLe : m ≤ 4 := by omega
  have hmPos : 1 ≤ m := by
    by_contra h
    have hm0 : m = 0 := by omega
    have hEq : I = Seed := by
      have hBounds := enlargement_chain_bounds hChain
      have hMissing : (Seed \ I).card = 0 := by omega
      have hNew : (I \ Seed).card = 0 := by omega
      have hMissingEmpty : Seed \ I = ∅ := card_eq_zero.mp hMissing
      have hNewEmpty : I \ Seed = ∅ := card_eq_zero.mp hNew
      exact Subset.antisymm
        (sdiff_eq_empty_iff_subset.mp hNewEmpty)
        (sdiff_eq_empty_iff_subset.mp hMissingEmpty)
    exact hSeedNonlocal (hEq ▸ hLocal)
  have hSeedHigh : Seed ∩ H = {v} := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxSeed, hxH⟩ := mem_inter.mp hx
      rcases mem_insert.mp (show x ∈ insert v C from hxSeed) with hEq | hxC
      · subst x
        simp
      · exact False.elim ((mem_sdiff.mp (mem_filter.mp hxC).1).2 hxH)
    · intro hx
      have hxv : x = v := mem_singleton.mp hx
      subst x
      exact mem_inter.mpr ⟨by simp [Seed], hvH⟩
  have hSeedHighCard : (Seed ∩ H).card = 1 := by rw [hSeedHigh]; simp
  have hWidthChain := enlargement_chain_high_count (H := H) hChain
  have hKeep := enlargement_chain_retains_lows hChain
    (empty_subset Seed) (subset_insert v C) (by simp)
  have hContacts : 8 - m ≤ bareContacts G (I \ H) u := by
    have hSub : C ∩ I ⊆ (I \ H).filter (Bare G u) := by
      intro x hx
      have hxC := (mem_inter.mp hx).1
      have hxI := (mem_inter.mp hx).2
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp (mem_filter.mp hxC).1).2⟩,
        (mem_filter.mp hxC).2⟩
    have hCard := card_le_card hSub
    change (C ∩ I).card ≤ bareContacts G (I \ H) u at hCard
    have hKeep' := hKeep
    rw [hCcard] at hKeep'
    omega
  have huI : u ∉ I := by
    intro huI
    have hPositive : 0 < bareContacts G (I \ H) u := by omega
    have hContact := card_pos.mp hPositive
    obtain ⟨x, hx⟩ := hContact
    have hxI := (mem_sdiff.mp (mem_filter.mp hx).1).1
    have hxBare := (mem_filter.mp hx).2
    exact hI huI hxI hxBare.1.ne hxBare.1
  have hRank : I.card = 10 ∨ I.card = 11 ∨ I.card = 12 ∨ I.card = 13 := by omega
  rcases hRank with h10 | h11 | h12 | h13
  · have hWidth : (I ∩ H).card ≤ 3 := by
      have := hWidthChain
      rw [hSeedHighCard] at this
      omega
    exact noP_large_eight_spoke_ten_profile_false hG hNo14 hH hLow hSpokes
      hAlpha hP hA hI h10 hLocal huH hu8 huI hWidth (by omega)
  · have hWidth : (I ∩ H).card ≤ 5 := by
      have := hWidthChain
      rw [hSeedHighCard] at this
      omega
    exact noP_large_eight_spoke_eleven_profile_false hG hNo14 hH hLow hSpokes
      hAlpha hP hA hI h11 hLocal huH hu8 huI hWidth (by omega)
  · have hWidth : (I ∩ H).card ≤ 7 := by
      have := hWidthChain
      rw [hSeedHighCard] at this
      omega
    obtain ⟨hk, ht, _, hr⟩ := noP_large_eight_spoke_twelve_profile_survivor
      hG hNo14 hH hLow hSpokes hAlpha hP hA hI h12 hLocal huH hu8 huI hWidth (by omega)
    have hOldLost : ((Seed ∩ H) \ I).card = 0 := by
      have hChainCount := hWidthChain
      rw [hSeedHighCard, ht] at hChainCount
      omega
    have hvI : v ∈ I := by
      by_contra hvI
      have hvMiss : v ∈ (Seed ∩ H) \ I := by
        simp [hSeedHigh]
        exact hvI
      have : 0 < ((Seed ∩ H) \ I).card := card_pos.mpr ⟨v, hvMiss⟩
      omega
    have hvU : v ∈ H.filter fun x => spokes G H x = 8 := by
      have hSub : I ∩ H.filter (fun x => spokes G H x = 8) ⊆ I ∩ H := by
        intro x hx
        exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩
      have hEq : I ∩ H.filter (fun x => spokes G H x = 8) = I ∩ H := by
        apply eq_of_subset_of_card_le hSub
        rw [hk, ht]
      have hvIH : v ∈ I ∩ H := mem_inter.mpr ⟨hvI, hvH⟩
      rw [← hEq] at hvIH
      exact (mem_inter.mp hvIH).2
    exact hvNot8 (mem_filter.mp hvU).2
  · have hWidth : (I ∩ H).card ≤ 9 := by
      have := hWidthChain
      rw [hSeedHighCard] at this
      omega
    obtain ⟨_, ht, hk, hr, _, _⟩ := noP_large_eight_spoke_maximum_profile_survivor
      hG hNo14 hH hLow hSpokes hAlpha hP hA hI h13 huH hu8 huI hWidth (by omega)
    have hOldLost : ((Seed ∩ H) \ I).card = 0 := by
      have hChainCount := hWidthChain
      rw [hSeedHighCard, ht] at hChainCount
      omega
    have hvI : v ∈ I := by
      by_contra hvI
      have hvMiss : v ∈ (Seed ∩ H) \ I := by simp [hSeedHigh, hvI]
      have : 0 < ((Seed ∩ H) \ I).card := card_pos.mpr ⟨v, hvMiss⟩
      omega
    have hvU : v ∈ H.filter fun x => spokes G H x = 8 := by
      have hSub : I ∩ H.filter (fun x => spokes G H x = 8) ⊆ I ∩ H := by
        intro x hx
        exact mem_inter.mpr ⟨(mem_inter.mp hx).1, (mem_filter.mp (mem_inter.mp hx).2).1⟩
      have hEq : I ∩ H.filter (fun x => spokes G H x = 8) = I ∩ H := by
        apply eq_of_subset_of_card_le hSub
        rw [hk, ht]
      have hvIH : v ∈ I ∩ H := mem_inter.mpr ⟨hvI, hvH⟩
      rw [← hEq] at hvIH
      exact (mem_inter.mp hvIH).2
    exact hvNot8 (mem_filter.mp hvU).2

#print axioms noP_large_eight_spoke_no_mixed_high_edge

end Erdos151.Order67.ThirteenHighThirteen
