import Order67PEmptyLowPuritySuccessors
import Order67PEmptyGradeCaps
import Order67PEmptyNoMixedIsolation

/-! The first local profile exclusion for the large eight-spoke class. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (spokes effective)
open Erdos151.Order67 (bareRemainingExcess)
open Erdos151.Order67.ManyHigh (spokeDeficit)
open Erdos151.Order67.TwelveHighUpper (eightTenHighs)
open Erdos151.Order67.ElevenHighThirteen (lows)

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

/-- If all eight-spoke highs are isolated in the high graph and at most four
highs are outside that class, an independent set pays at most the low baseline,
three extra units per selected high, and the residual two-bin X term. -/
theorem noP_isolated_eight_spoke_effective_cap
    (hH : H.card = 13)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hI : G.IsIndepSet I)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, v ≠ u → ¬ G.Adj u v) :
    let U := H.filter (fun v => spokes G H v = 8)
    let X := H \ U
    let t := (I ∩ H).card
    let s := (I ∩ X).card
    effective G I ≤ 5 * I.card + 3 * t + (X.card - s) * min 2 s - s := by
  classical
  dsimp only
  let U := H.filter (fun v => spokes G H v = 8)
  let X := H \ U
  let S := I ∩ H
  let K := I ∩ U
  let Z := I ∩ X
  let Y := H \ I
  let t := S.card
  let s := Z.card
  let x := (X \ I).card
  have hUsub : U ⊆ H := filter_subset _ _
  have hXsub : X ⊆ H := sdiff_subset
  have hKZ : S = K ∪ Z := by
    ext z
    simp only [S, K, Z, X, U, mem_inter, mem_union, mem_sdiff, mem_filter]
    tauto
  have hDisj : Disjoint K Z := by
    apply Finset.disjoint_left.mpr
    intro z hzK hzZ
    exact (mem_sdiff.mp (mem_inter.mp hzZ).2).2 (mem_inter.mp hzK).2
  have hKt : K.card + Z.card = t := by
    change K.card + Z.card = S.card
    calc
      K.card + Z.card = (K ∪ Z).card := (card_union_of_disjoint hDisj).symm
      _ = S.card := by rw [← hKZ]
  have hXpart : x + s = X.card := by
    have hp := card_sdiff_add_card_inter X I
    rw [inter_comm X I] at hp
    change x + s = X.card at hp
    exact hp
  have hLowSum : (∑ z ∈ I \ H, bareDegree G z) ≤ 5 * (I \ H).card := by
    calc
      _ ≤ ∑ z ∈ I \ H, (5 : ℕ) := by
        apply sum_le_sum
        intro z hz
        exact hLow z (mem_sdiff.mp hz).2
      _ = _ := by simp [Nat.mul_comm]
  have hSelectedHigh :
      (∑ z ∈ S, bareContacts G (univ \ H) z) ≤ 7 * t + K.card := by
    calc
      _ ≤ ∑ z ∈ S, (7 + if z ∈ U then 1 else 0) := by
        apply sum_le_sum
        intro z hz
        have hzH := (mem_inter.mp hz).2
        by_cases hzU : z ∈ U
        · have hz8 := (mem_filter.mp hzU).2
          have : bareContacts G (univ \ H) z = 8 := by
            simpa [spokes, lows] using hz8
          rw [this, if_pos hzU]
        · have hNot8 : spokes G H z ≠ 8 := by
            intro hz8
            exact hzU (mem_filter.mpr ⟨hzH, hz8⟩)
          have hzSp := hSpokes z hzH
          have : bareContacts G (univ \ H) z = spokes G H z := by
            simp [spokes, lows]
          rw [this]
          simp [hzU]
          omega
      _ = 7 * t + K.card := by
        have hCount : (∑ z ∈ S, if z ∈ U then (1 : ℕ) else 0) = K.card := by
          rw [← sum_filter]
          have hFilt : S.filter (fun z => z ∈ U) = K := by
            ext z
            simp only [Finset.mem_filter, S, K, Finset.mem_inter]
            constructor
            · rintro ⟨⟨hzI, hzH⟩, hzU⟩
              exact ⟨hzI, hzU⟩
            · rintro ⟨hzI, hzU⟩
              exact ⟨⟨hzI, hUsub hzU⟩, hzU⟩
          rw [hFilt]
          simp
        rw [sum_add_distrib, sum_const, hCount]
        simp [t, Nat.mul_comm]
  have hOmittedPoint (y : Fin 67) (hy : y ∈ Y) :
      min (bareContacts G S y) 2 ≤ if y ∈ X then min 2 s else 0 := by
    have hyH := (mem_sdiff.mp hy).1
    have hyI := (mem_sdiff.mp hy).2
    by_cases hyX : y ∈ X
    · have hSub : S.filter (Bare G y) ⊆ Z := by
        intro z hz
        have hzS := (mem_filter.mp hz).1
        have hzBare := (mem_filter.mp hz).2
        have hzH := (mem_inter.mp hzS).2
        have hzI := (mem_inter.mp hzS).1
        have hzX : z ∈ X := by
          by_contra hzNotX
          have hzU : z ∈ U := by
            by_contra hzNotU
            exact hzNotX (mem_sdiff.mpr ⟨hzH, hzNotU⟩)
          have hAdj := hIso z hzH (mem_filter.mp hzU).2 y hyH (G.ne_of_adj hzBare.1)
          exact hAdj hzBare.1.symm
        exact mem_inter.mpr ⟨hzI, hzX⟩
      have hContact : bareContacts G S y ≤ s := by
        unfold bareContacts
        exact card_le_card hSub
      simp [hyX]
      omega
    · have hContactZero : bareContacts G S y = 0 := by
        unfold bareContacts
        apply card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        intro z hzS hzBare
        have hzH := (mem_inter.mp hzS).2
        by_cases hzU : z ∈ U
        · have hNo := hIso z hzH (mem_filter.mp hzU).2 y hyH (G.ne_of_adj hzBare.1)
          exact hNo hzBare.1.symm
        · have hyU : y ∈ U := by
            by_contra hyNotU
            exact hyX (mem_sdiff.mpr ⟨hyH, hyNotU⟩)
          have hNo := hIso y hyH (mem_filter.mp hyU).2 z hzH (G.ne_of_adj hzBare.1).symm
          exact hNo hzBare.1
      simp [hyX, hContactZero]
  have hOmitted :
      (∑ y ∈ Y, min (bareContacts G S y) 2) ≤ x * min 2 s := by
    have hSub : Y ∩ X = X \ I := by
      ext y
      simp only [Y, mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨hyH,hyI⟩,hyX⟩
        exact ⟨hyX,hyI⟩
      · rintro ⟨hyX,hyI⟩
        exact ⟨⟨hXsub hyX,hyI⟩,hyX⟩
    calc
      _ ≤ ∑ y ∈ Y, (if y ∈ X then min 2 s else 0) := by
        apply sum_le_sum
        intro y hy
        exact hOmittedPoint y hy
      _ = ∑ y ∈ Y ∩ X, min 2 s := by
        rw [← sum_filter]
        congr 1
      _ = x * min 2 s := by rw [hSub]; simp [x, Nat.mul_comm]
  have hEff := effective_sum_le_capped_high_contacts (G := G) (H := H) hI
  have hParts : (I \ H).card + t = I.card := by
    simpa [S, t] using card_sdiff_add_card_inter I H
  have hEff' : effective G I ≤
      (∑ z ∈ I \ H, bareDegree G z) +
        (∑ z ∈ S, bareContacts G (univ \ H) z) +
        (∑ y ∈ H \ I, min (bareContacts G S y) 2) := by
    simpa [effective, S] using hEff
  have hBound : effective G I ≤ 5 * (I \ H).card + (7 * t + K.card) + x * min 2 s := by
    calc
      effective G I ≤
        (∑ z ∈ I \ H, bareDegree G z) +
          (∑ z ∈ S, bareContacts G (univ \ H) z) +
          (∑ y ∈ H \ I, min (bareContacts G S y) 2) := hEff'
      _ ≤ 5 * (I \ H).card + (7 * t + K.card) + x * min 2 s := by
          have hOmitted' : (∑ y ∈ H \ I, min (bareContacts G S y) 2) ≤ x * min 2 s := by
            have hY : H \ I = Y := rfl
            rw [hY]
            exact hOmitted
          omega
  have hKT : K.card ≤ t := by omega
  have hEq : X.card - s = x := by omega
  have hTarget : effective G I ≤
      5 * I.card + 3 * t + x * min 2 s - s := by
    have hKrel : K.card = t - s := by omega
    have hn : (I \ H).card = I.card - t := by omega
    rw [hn, hKrel] at hBound
    omega
  rw [← hEq] at hTarget
  simpa [U, X, S, K, Z, t, s, x] using hTarget

#print axioms noP_isolated_eight_spoke_effective_cap

/-- Mark the omitted eight-spoke center: its retained contacts can be added
to the isolated effective cap, with the same residual contribution from X. -/
theorem isolated_eight_spoke_marked_cap
    (hH : H.card = 13)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hI : G.IsIndepSet I)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, v ≠ u → ¬ G.Adj u v)
    {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I) :
    let U := H.filter (fun v => spokes G H v = 8)
    let X := H \ U
    let t := (I ∩ H).card
    let s := (I ∩ X).card
    effective G I + bareContacts G (I \ H) u ≤
      5 * I.card + 3 * t + 2 + (X.card - s) * min 2 s - s := by
  classical
  let U := H.filter (fun v => spokes G H v = 8)
  let X := H \ U
  let S := I ∩ H
  let Z := I ∩ X
  let Y := (H \ I).erase u
  let r := bareContacts G (I \ H) u
  let s := Z.card
  let t := S.card
  let x := (X \ I).card
  have hXsub : X ⊆ H := sdiff_subset
  have hU : u ∈ U := mem_filter.mpr ⟨huH,hu8⟩
  have hCenter : (bareRetainedLows G H I u).card = r := by
    simp [bareRetainedLows, r, bareContacts]
  have hCap := bare_terminal_remaining_excess_cap hI huH huI
    (fun z hz => hLow z (mem_sdiff.mp hz).2)
    (fun z hz => hSpokes z (mem_inter.mp hz).2) (le_refl (effective G I))
  let deficits (z : Fin 67) := 8 - spokes G H z
  have hSpokeDef : (∑ z ∈ S, spokes G H z) + (∑ z ∈ S, deficits z) = 8 * t := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ z ∈ S, (8 : ℕ) := sum_congr rfl (fun z hz => by
        have hsp := hSpokes z (mem_inter.mp hz).2
        simp only [deficits]
        omega)
      _ = _ := by simp [t, Nat.mul_comm]
  have hYcard : Y.card + t + 1 = 13 := by
    have hY : (H \ I).card + S.card = H.card := by
      simpa [S, inter_comm] using card_sdiff_add_card_inter H I
    have huY : u ∈ H \ I := mem_sdiff.mpr ⟨huH,huI⟩
    have hy := card_erase_add_one huY
    dsimp [Y, t]
    omega
  have hAllContact :
      (∑ y ∈ Y, (2 - bareContacts G S y)) +
        (∑ y ∈ Y, min (bareContacts G S y) 2) = 2 * Y.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ y ∈ Y, (2 : ℕ) := sum_congr rfl (fun y _ => by omega)
      _ = _ := by simp [Nat.mul_comm]
  have hOmitted : (∑ y ∈ Y, min (bareContacts G S y) 2) ≤ x * min 2 s := by
    have hPoint (y : Fin 67) (hy : y ∈ Y) :
        min (bareContacts G S y) 2 ≤ if y ∈ X then min 2 s else 0 := by
      have hyH := (mem_sdiff.mp (mem_erase.mp hy).2).1
      have hyI := (mem_sdiff.mp (mem_erase.mp hy).2).2
      by_cases hyX : y ∈ X
      · have hSub : S.filter (Bare G y) ⊆ Z := by
          intro z hz
          have hzS := (mem_filter.mp hz).1
          have hzBare := (mem_filter.mp hz).2
          have hzH := (mem_inter.mp hzS).2
          have hzI := (mem_inter.mp hzS).1
          have hzX : z ∈ X := by
            by_contra hzNotX
            have hzU : z ∈ U := by
              by_contra hzNotU
              exact hzNotX (mem_sdiff.mpr ⟨hzH,hzNotU⟩)
            exact hIso z hzH (mem_filter.mp hzU).2 y hyH (G.ne_of_adj hzBare.1) hzBare.1.symm
          exact mem_inter.mpr ⟨hzI,hzX⟩
        have hC : bareContacts G S y ≤ s := by
          unfold bareContacts
          exact card_le_card hSub
        simp [hyX]
        omega
      · have hZero : bareContacts G S y = 0 := by
          unfold bareContacts
          apply card_eq_zero.mpr
          apply Finset.filter_eq_empty_iff.mpr
          intro z hzS hzBare
          have hzH := (mem_inter.mp hzS).2
          by_cases hzU : z ∈ U
          · exact hIso z hzH (mem_filter.mp hzU).2 y hyH
              (G.ne_of_adj hzBare.1) hzBare.1.symm
          · have hyU : y ∈ U := by
              by_contra hyNotU
              exact hyX (mem_sdiff.mpr ⟨hyH,hyNotU⟩)
            exact hIso y hyH (mem_filter.mp hyU).2 z hzH
              (G.ne_of_adj hzBare.1).symm hzBare.1
        simp [hyX,hZero]
    have hYX : Y ∩ X = X \ I := by
      ext y
      simp only [Y, mem_inter, mem_erase, mem_sdiff]
      constructor
      · rintro ⟨⟨hyu,hyH,hyI⟩,hyX⟩
        exact ⟨hyX,hyI⟩
      · rintro ⟨hyX,hyI⟩
        have hyu : y ≠ u := by
          intro heq
          subst y
          exact (mem_sdiff.mp hyX).2 hU
        exact ⟨⟨hyu,hXsub hyX,hyI⟩,hyX⟩
    calc
      _ ≤ ∑ y ∈ Y, (if y ∈ X then min 2 s else 0) := by
        apply sum_le_sum
        intro y hy
        exact hPoint y hy
      _ = ∑ y ∈ Y ∩ X, min 2 s := by
        rw [← sum_filter]
        have hFilt : Y.filter (fun y => y ∈ X) = Y ∩ X := by
          ext y
          simp
        rw [hFilt]
      _ = x * min 2 s := by rw [hYX]; simp [x, Nat.mul_comm]
  have hs : s ≤ X.card := by
    dsimp [s,Z]
    exact card_le_card inter_subset_right
  have hXcross :
      (∑ y ∈ Y, min (bareContacts G S y) 2) ≤ x * min 2 s := hOmitted
  have hCap' := hCap
  rw [hCenter] at hCap'
  have hCap'' : effective G I + r + (∑ z ∈ S, deficits z) +
      (∑ y ∈ Y, (2 - bareContacts G S y)) + bareRemainingExcess G H I u ≤
      5 * I.card + t + 26 := by
    simpa [deficits,spokes,lows,Y,S,t,hH] using hCap'
  have hCapRearranged : effective G I + r ≤
      5 * I.card - 5 * t + (∑ z ∈ S, spokes G H z) + 2 +
        (∑ y ∈ Y, min (bareContacts G S y) 2) := by
    have hSum := hSpokeDef
    have hContact := hAllContact
    have hCard := hYcard
    have hMain := hCap''
    omega
  have hSumSpokes : (∑ z ∈ S, spokes G H z) ≤ 7 * t + (I ∩ U).card := by
    calc
      _ ≤ ∑ z ∈ S, (7 + if z ∈ U then 1 else 0) := by
        apply sum_le_sum
        intro z hz
        by_cases hzU : z ∈ U
        · have hz8 := (mem_filter.mp hzU).2
          simp [hzU]
          omega
        · have hzH := (mem_inter.mp hz).2
          have hzNot8 : spokes G H z ≠ 8 := by
            intro h
            exact hzU (mem_filter.mpr ⟨hzH,h⟩)
          have := hSpokes z hzH
          simp [hzU]
          omega
      _ = 7 * t + (I ∩ U).card := by
        have hCount : (∑ z ∈ S, if z ∈ U then (1 : ℕ) else 0) = (I ∩ U).card := by
          rw [← sum_filter]
          have hFilt : S.filter (fun z => z ∈ U) = I ∩ U := by
            ext z
            simp only [Finset.mem_filter, S, Finset.mem_inter]
            constructor
            · rintro ⟨⟨hzI,hzH⟩,hzU⟩
              exact ⟨hzI,hzU⟩
            · rintro ⟨hzI,hzU⟩
              exact ⟨⟨hzI,(mem_filter.mp hzU).1⟩,hzU⟩
          rw [hFilt]
          simp
        rw [sum_add_distrib, sum_const, hCount]
        simp [t, Nat.mul_comm]
  have hCapFinal : effective G I + r ≤
      5 * I.card + 3 * t + 2 + x * min 2 s - s := by
    have hPart : (I ∩ U).card + Z.card = t := by
      have hDis : Disjoint (I ∩ U) Z := by
        apply Finset.disjoint_left.mpr
        intro z hzU hzX
        exact (mem_sdiff.mp (mem_inter.mp hzX).2).2 (mem_inter.mp hzU).2
      have hUnion : S = (I ∩ U) ∪ Z := by
        ext z
        simp only [S,Z,X,U,mem_inter,mem_union,mem_sdiff,mem_filter]
        tauto
      change (I ∩ U).card + Z.card = S.card
      calc
        _ = ((I ∩ U) ∪ Z).card := (card_union_of_disjoint hDis).symm
        _ = S.card := by rw [← hUnion]
    have hn : (I \ H).card + t = I.card := by
      simpa [S,t] using card_sdiff_add_card_inter I H
    have h0 := hCapRearranged
    omega
  have hEq : X.card - s = x := by
    have hp := card_sdiff_add_card_inter X I
    rw [inter_comm X I] at hp
    dsimp [x,s,Z]
    omega
  rw [← hEq] at hCapFinal
  simpa [U,X,S,Z,t,s,x,r] using hCapFinal

open Classical in
theorem noP_isolated_eight_spoke_marked_cap
    (hH : H.card = 13)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hI : G.IsIndepSet I)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, v ≠ u → ¬ G.Adj u v)
    (_hXcard : (H \ H.filter (fun v => spokes G H v = 8)).card ≤ 4)
    {u : Fin 67} (huH : u ∈ H) (hu8 : spokes G H u = 8) (huI : u ∉ I) :
    let U := H.filter (fun v => spokes G H v = 8)
    let X := H \ U
    let t := (I ∩ H).card
    let s := (I ∩ X).card
    effective G I + bareContacts G (I \ H) u ≤
      5 * I.card + 3 * t + 2 + (X.card - s) * min 2 s - s :=
  isolated_eight_spoke_marked_cap hH hSpokes hLow hI hIso huH hu8 huI

#print axioms noP_isolated_eight_spoke_marked_cap

end Erdos151.Order67.ThirteenHighThirteen
