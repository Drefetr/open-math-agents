import Order67SoleIsolateDomination

/-! Rank and discarded-anchor obstruction for an independent triple in a
private fiber at the sole isolated mark. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem private_rank_bare_symm {u v : Fin n} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨w, hwu, hwv⟩ => h.2 ⟨w, hwv, hwu⟩⟩

/-- A terminal reached from a ten containing three highs and seven old lows
can only be the XI case. This isolates the rank arithmetic independently of
the graph projection: `r` counts retained old lows, `t` the high width, and
`delta` the selected eight-spoke deficit. -/
theorem sole_isolate_private_triple_terminal_rank
    {m r t delta highGrade : Nat}
    (hm : m <= 2) (hmpos : 1 <= m)
    (hr : 7 - m <= r) (ht : t <= 3 + 2 * m) (hdelta : t <= delta)
    (hRaw : (if m = 0 then 63 else if m = 1 then 74 else 84) + (r - 2) <=
      5 * (10 + m - t) + highGrade)
    (hGrade : highGrade <= 10 * t)
    (hMarked : (if m = 0 then 63 else if m = 1 then 74 else 84) + r + delta <=
      5 * (10 + m) + 28 + t) :
    m = 1 /\ t = 5 /\ delta <= 8 /\ 48 <= highGrade := by
  have hCases : m = 0 \/ m = 1 \/ m = 2 := by omega
  rcases hCases with hm0 | hm1 | hm2
  · subst m
    simp at hRaw hMarked
    have htLower : 4 <= t := by omega
    omega
  · subst m
    simp at hRaw hMarked
    have htLower : 5 <= t := by omega
    have htExact : t = 5 := by omega
    have hDeltaCap : delta <= 8 := by omega
    have hGradeFloor : 48 <= highGrade := by omega
    exact ⟨rfl, htExact, hDeltaCap, hGradeFloor⟩
  · subst m
    simp at hRaw hMarked
    have hDeltaCap : delta <= t - 1 := by omega
    omega

/-- The XI grade and spoke budgets force the five selected nonmark highs to
have exactly three D=(10,6) and two R=(9,7) types. The set `A` is the triple
of high entrants, whose retention is established by the chain wrapper below. -/
theorem sole_isolate_private_triple_xi_profile
    {S : Finset (Fin n)}
    (grade spoke : Fin n -> Nat)
    (hScard : S.card = 5)
    (hSpoke : forall z, z ∈ S -> spoke z <= 7)
    (hGrade : forall z, z ∈ S -> grade z <= 10)
    (hGradeBound : forall z, z ∈ S -> grade z <= 8 + (8 - spoke z))
    (hDelta : (∑ z ∈ S, (8 - spoke z)) <= 8)
    (hGradeSum : 48 <= (∑ z ∈ S, grade z)) :
    (S.filter (fun z => grade z = 10)).card = 3 /\
    (S.filter (fun z => grade z = 9)).card = 2 /\
    (forall z, z ∈ S -> (grade z = 10 /\ spoke z = 6) \/
      (grade z = 9 /\ spoke z = 7)) /\
    (S.filter (fun z => spoke z = 6)).card = 3 := by
  classical
  have hDefPos (z : Fin n) (hz : z ∈ S) : 1 <= 8 - spoke z := by
    have := hSpoke z hz
    omega
  have hSumUpper : (∑ z ∈ S, grade z) <=
      8 * S.card + (∑ z ∈ S, (8 - spoke z)) := by
    calc
      _ <= ∑ z ∈ S, (8 + (8 - spoke z)) := sum_le_sum hGradeBound
      _ = _ := by simp [sum_add_distrib, Nat.mul_comm]
  have hExact : (∑ z ∈ S, grade z) = 48 := by omega
  have hDeltaExact : (∑ z ∈ S, (8 - spoke z)) = 8 := by
    have hLower : 8 * S.card + 8 <= 48 := by omega
    rw [hScard] at hLower
    omega
  have hEachExact (z : Fin n) (hz : z ∈ S) :
      grade z = 8 + (8 - spoke z) := by
    by_contra hNe
    have hStrict : grade z < 8 + (8 - spoke z) := by
      have hLe := hGradeBound z hz
      omega
    have hSumStrict := sum_lt_sum hGradeBound ⟨z, hz, hStrict⟩
    have hTotal : (∑ w ∈ S, (8 + (8 - spoke w))) = 48 := by
      rw [sum_add_distrib]
      simp [hScard, hDeltaExact, Nat.mul_comm]
    have hGradeSumEq : (∑ w ∈ S, grade w) = 48 := hExact
    rw [hTotal, hGradeSumEq] at hSumStrict
    omega
  have hType (z : Fin n) (hz : z ∈ S) :
      (grade z = 10 /\ spoke z = 6) \/ (grade z = 9 /\ spoke z = 7) := by
    have hEq := hEachExact z hz
    have hPos := hDefPos z hz
    have hG := hGrade z hz
    have hC := hSpoke z hz
    omega
  let D := S.filter (fun z => spoke z = 6)
  have hDefDecomp : (∑ z ∈ S, (8 - spoke z)) = S.card + D.card := by
    calc
      _ = ∑ z ∈ S, (1 + if z ∈ D then 1 else 0) := by
        apply sum_congr rfl
        intro z hz
        have ht := hType z hz
        have he := hEachExact z hz
        have hc := hSpoke z hz
        rcases ht with ⟨hg, hc6⟩ | ⟨hg, hc7⟩
        · simp [D, hz, hc6]
        · simp [D, hz, hc7]
      _ = S.card + D.card := by
        simp [D, sum_add_distrib]
        exact congrArg Finset.card (by
          ext z
          simp [D])
  have hDCard : D.card = 3 := by
    rw [hDefDecomp, hScard] at hDeltaExact
    omega
  have hTenFilter : S.filter (fun z => grade z = 10) = D := by
    ext z
    simp only [mem_filter]
    constructor
    · rintro ⟨hz, hg⟩
      have ht := hType z hz
      rcases ht with ⟨_, hc⟩ | ⟨hg9, _⟩
      · exact mem_filter.mpr ⟨hz, by omega⟩
      · omega
    · intro hz
      obtain ⟨hzS, hc⟩ := mem_filter.mp hz
      have he := hEachExact z hzS
      refine ⟨hzS, ?_⟩
      omega
  have hNineFilter : (S.filter (fun z => grade z = 9)).card = 2 := by
    have hPartition : S.filter (fun z => grade z = 10) ∪
        S.filter (fun z => grade z = 9) = S := by
      ext z
      simp only [mem_union, mem_filter]
      constructor
      · rintro (⟨hz, hg⟩ | ⟨hz, hg⟩) <;> exact hz
      · intro hz
        rcases hType z hz with ⟨hg, _⟩ | ⟨hg, _⟩
        · exact Or.inl ⟨hz, hg⟩
        · exact Or.inr ⟨hz, hg⟩
    have hDisjoint : Disjoint (S.filter (fun z => grade z = 10))
        (S.filter (fun z => grade z = 9)) := by
      apply Finset.disjoint_left.mpr
      intro z hz10 hz9
      have h10 := (mem_filter.mp hz10).2
      have h9 := (mem_filter.mp hz9).2
      omega
    have hCard := card_union_of_disjoint hDisjoint
    rw [hPartition, hScard, hTenFilter, hDCard] at hCard
    omega
  have hTenCard : (S.filter (fun z => grade z = 10)).card = 3 := by
    rw [hTenFilter, hDCard]
  exact ⟨hTenCard, hNineFilter, hType, hDCard⟩

/-- Three retained high entrants bare to the discarded anchor contradict a
zero-excess XI row. -/
theorem sole_isolate_private_triple_xi_anchor_contradiction
    {S A : Finset (Fin n)} {p : Fin n}
    (hAcard : A.card = 3) (hASub : A ⊆ S)
    (hBare : forall z, z ∈ A -> Bare G z p)
    (hZeroLowExcess : bareContacts G S p <= 2) : False := by
  classical
  have hContact : A ⊆ (S.filter (fun z => Bare G p z)) := by
    intro z hz
    exact mem_filter.mpr ⟨hASub hz, private_rank_bare_symm (hBare z hz)⟩
  have hCard : 3 <= (S.filter (Bare G p)).card := by
    calc
      3 = A.card := hAcard.symm
      _ <= (S.filter (Bare G p)).card := card_le_card hContact
  have hZero := hZeroLowExcess
  change (S.filter (Bare G p)).card <= 2 at hZero
  omega

/-- The projected XI profile already rules out an independent private triple
when all three entrants survive and the discarded anchor has zero low excess. -/
theorem sole_isolate_private_triple_xi_contradiction_of_profile
    {S A : Finset (Fin n)} {p : Fin n}
    (grade spoke : Fin n -> Nat)
    (hScard : S.card = 5) (hAcard : A.card = 3) (hASub : A ⊆ S)
    (hSpoke : forall z, z ∈ S -> spoke z <= 7)
    (hGrade : forall z, z ∈ S -> grade z <= 10)
    (hGradeBound : forall z, z ∈ S -> grade z <= 8 + (8 - spoke z))
    (hDelta : (∑ z ∈ S, (8 - spoke z)) <= 8)
    (hGradeSum : 48 <= (∑ z ∈ S, grade z))
    (hBare : forall z, z ∈ A -> Bare G z p)
    (hZeroLowExcess : bareContacts G S p <= 2) : False := by
  have hRank := sole_isolate_private_triple_xi_profile grade spoke hScard
    hSpoke hGrade hGradeBound hDelta hGradeSum
  exact sole_isolate_private_triple_xi_anchor_contradiction hAcard hASub hBare hZeroLowExcess

/-- Ambient XI obstruction after replacing one low of the sole mark's bare
eight by three independent ordinary-private high holders. The inputs describe
the resulting independent ten `K` and one local enlargement to `J`; the rank
and zero-low-excess conditions are derived here from the standard floors. -/
theorem sole_isolate_private_triple_local_xi_impossible
    {H I A K J : Finset (Fin n)} {x p : Fin n} {m : Nat}
    (hH : H.card = 14) (hx : x ∈ H) (hEight : bareDegree G x = 8)
    (hIso : bareContacts G H x = 0)
    (hIcard : I.card = 8) (hIHigh : I ∩ H = ∅)
    (hOld : ∀ z ∈ I, Bare G x z) (hp : p ∈ I)
    (hAcard : A.card = 3) (hAinK : A ⊆ K)
    (hAAdj : ∀ z ∈ A, G.Adj z p)
    (hKcard : K.card = 10) (hKHighSub : K ∩ H ⊆ A)
    (hKOld : I.erase p ⊆ K) (hpNotK : p ∉ K) (hKInd : G.IsIndepSet K)
    (hChain : OrdinaryEnlargementChain G K J m)
    (hJInd : G.IsIndepSet J) (hJLocal : OrdinaryLocal G J)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hUnique : ∀ z ∈ H, z ≠ x → bareContacts G (univ \ H) z ≤ 7)
    (hNoT : ∀ z ∈ H, bareDegree G z = 10 → bareContacts G (univ \ H) z ≤ 6)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloors : ∀ S : Finset (Fin n), OrdinaryLocal G S →
      let pack := ∑ z ∈ univ \ S, min (bareContacts G S z) 2
      (S.card = 9 → 52 ≤ pack) ∧ (S.card = 10 → 63 ≤ pack) ∧
      (S.card = 11 → 74 ≤ pack) ∧ (S.card = 12 → 84 ≤ pack)) : False := by
  classical
  let L := I.erase p
  let S := J ∩ H
  let t := S.card
  let r := (L ∩ J).card
  let delta := ∑ z ∈ S, (8 - bareContacts G (univ \ H) z)
  let highGrade := ∑ z ∈ S, bareDegree G z
  have hChainB := hChain.toEnlargementChain
  obtain ⟨hJCard, hLost, hNew⟩ := enlargement_chain_bounds hChainB
  have hJCard' : J.card = 10 + m := by rw [hJCard, hKcard]
  have hMaxJ := hMax J hJInd
  have hm : m ≤ 2 := by rw [hJCard'] at hMaxJ; omega
  have hStartHigh : (K ∩ H).card ≤ 3 := (card_le_card hKHighSub).trans (by rw [hAcard])
  have hWidth : t ≤ 3 + 2 * m := by
    have h := enlargement_chain_high_count (H := H) hChainB
    change t + ((K ∩ H) \ J).card ≤ (K ∩ H).card + 2 * m at h
    omega
  have hLostOld : (L \ J).card ≤ m := by
    have hSub : L \ J ⊆ K \ J := sdiff_subset_sdiff_left J hKOld
    exact (card_le_card hSub).trans hLost
  have hLcard : L.card = 7 := by
    have h := card_erase_of_mem hp
    rw [hIcard] at h
    exact h
  have hKLocalImpossible : ¬ OrdinaryLocal G K := by
    intro hKLocal
    have hKFloor := (hFloors K hKLocal).2.1 (by omega : K.card = 10)
    have hxK : x ∉ K := by
      intro hxK
      have hLpos : 0 < L.card := by rw [hLcard]; omega
      obtain ⟨z, hzL⟩ := Finset.card_pos.mp hLpos
      have hzI : z ∈ I := mem_of_mem_erase hzL
      have hzK := hKOld hzL
      exact hKInd hxK hzK (hOld z hzI).1.ne (hOld z hzI).1
    have hKRaw := terminal_floor_add_excess_le_bare_degree_sum
      hKInd hx hxK hKFloor
    have hKParts : (K \ H).card + (K ∩ H).card = 10 := by
      have h := card_inter_add_card_sdiff K H
      rw [hKcard] at h
      omega
    have hKLowSum : (∑ z ∈ K \ H, bareDegree G z) ≤ 5 * (K \ H).card := by
      calc
        _ ≤ ∑ _z ∈ K \ H, (5 : Nat) := sum_le_sum (fun z hz => hLow z (mem_sdiff.mp hz).2)
        _ = 5 * (K \ H).card := by simp [Nat.mul_comm]
    have hKHighSum : (∑ z ∈ K ∩ H, bareDegree G z) ≤ 10 * (K ∩ H).card := by
      calc
        _ ≤ ∑ _z ∈ K ∩ H, (10 : Nat) := sum_le_sum (fun z hz => hHigh z (mem_inter.mp hz).2)
        _ = 10 * (K ∩ H).card := by simp [Nat.mul_comm]
    have hKSplit : (∑ z ∈ K \ H, bareDegree G z) +
        (∑ z ∈ K ∩ H, bareDegree G z) = ∑ z ∈ K, bareDegree G z := by
      have h := sum_sdiff (f := bareDegree G) (show K ∩ H ⊆ K from inter_subset_left)
      rw [sdiff_inter_self_left] at h
      simpa [Nat.add_comm] using h
    have hxKContacts : 7 ≤ bareContacts G K x := by
      have hSub : L ⊆ K.filter (Bare G x) := by
        intro z hz
        have hzI : z ∈ I := mem_of_mem_erase hz
        exact mem_filter.mpr ⟨hKOld hz, hOld z hzI⟩
      have hCard := card_le_card hSub
      change L.card ≤ bareContacts G K x at hCard
      rw [hLcard] at hCard
      exact hCard
    have hKSumUpper : (∑ z ∈ K, bareDegree G z) ≤ 65 := by
      rw [← hKSplit]
      have hKLowCard : (K \ H).card = 10 - (K ∩ H).card := by omega
      rw [hKLowCard] at hKLowSum
      omega
    have hKSumLower : 68 ≤ (∑ z ∈ K, bareDegree G z) := by omega
    omega
  have hmpos : 1 ≤ m := by
    by_contra hnot
    have hm0 : m = 0 := by omega
    subst m
    cases hChain with
    | refl => exact hKLocalImpossible hJLocal
  have hRetained : 7 - m ≤ r := by
    have hParts := card_sdiff_add_card_inter L J
    rw [hLcard] at hParts
    omega
  have hxOut : x ∉ J := by
    intro hxJ
    have hPos : 0 < r := by omega
    obtain ⟨z, hz⟩ := card_pos.mp hPos
    have hzL : z ∈ L := (mem_inter.mp hz).1
    have hzJ : z ∈ J := (mem_inter.mp hz).2
    have hzI := mem_of_mem_erase hzL
    exact hJInd hxJ hzJ (hOld z hzI).1.ne (hOld z hzI).1
  have hCenterContacts : r ≤ bareContacts G J x := by
    apply card_le_card
    intro z hz
    have hzL := (mem_inter.mp hz).1
    have hzJ := (mem_inter.mp hz).2
    have hzI := mem_of_mem_erase hzL
    exact mem_filter.mpr ⟨hzJ, hOld z hzI⟩
  have hFloor :
      (if m = 0 then 63 else if m = 1 then 74 else 84) ≤
        ∑ z ∈ univ \ J, min (bareContacts G J z) 2 := by
    obtain ⟨h9, h10, h11, h12⟩ := hFloors J hJLocal
    have hCases : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases hCases with hm0 | hm1 | hm2
    · subst m
      simpa [hJCard'] using h10 (by omega)
    · subst m
      simpa [hJCard'] using h11 (by omega)
    · subst m
      simpa [hJCard'] using h12 (by omega)
  have hRawStrong := terminal_floor_add_excess_le_bare_degree_sum
    hJInd hx hxOut hFloor
  have hParts : (J \ H).card + t = J.card := by
    have := card_inter_add_card_sdiff J H
    simpa [S, t, Nat.add_comm] using this
  have hLowSum : (∑ z ∈ J \ H, bareDegree G z) ≤ 5 * (J \ H).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (fun z hz => hLow z (mem_sdiff.mp hz).2) :
        (∑ z ∈ J \ H, bareDegree G z) ≤ ∑ _z ∈ J \ H, 5)
  have hGradeUpper : highGrade ≤ 10 * t := by
    simpa [highGrade, t, Nat.mul_comm] using
      (sum_le_sum (fun z hz => hHigh z (mem_inter.mp hz).2) :
        (∑ z ∈ J ∩ H, bareDegree G z) ≤ ∑ _z ∈ J ∩ H, 10)
  have hTotalSplit : (∑ z ∈ J \ H, bareDegree G z) + highGrade =
      ∑ z ∈ J, bareDegree G z := by
    have h := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
    rw [sdiff_inter_self_left] at h
    simpa [highGrade, S] using h
  have hRawFloor :
      (if m = 0 then 63 else if m = 1 then 74 else 84) + (r - 2) ≤
        5 * (10 + m - t) + highGrade := by
    have hCenterRaw :
        (if m = 0 then 63 else if m = 1 then 74 else 84) + (r - 2) ≤
          ∑ z ∈ J, bareDegree G z := by
      change (if m = 0 then 63 else if m = 1 then 74 else 84) +
        (bareContacts G J x - 2) + _ + _ ≤ _ at hRawStrong
      omega
    rw [← hTotalSplit] at hCenterRaw
    omega
  have hDeltaLower : t ≤ delta := by
    have hPoint (z : Fin n) (hz : z ∈ S) : 1 ≤ 8 - bareContacts G (univ \ H) z := by
      have hzH := (mem_inter.mp hz).2
      have hzNe : z ≠ x := by
        intro he
        subst z
        exact hxOut (mem_inter.mp hz).1
      have hc := hUnique z hzH hzNe
      omega
    calc
      t = ∑ _z ∈ S, (1 : Nat) := by simp [t]
      _ ≤ delta := by
        exact sum_le_sum hPoint
  have hMarkedBound :
      (if m = 0 then 63 else if m = 1 then 74 else 84) + r + delta ≤
        5 * (10 + m) + 28 + t := by
    have hMark := bare_selected_spoke_deficit_center_and_shortage_bound
      hJInd hH hx hxOut hLow hSpokes hFloor
    change (if m = 0 then 63 else if m = 1 then 74 else 84) +
      bareContacts G (J \ H) x + delta + _ ≤ 5 * J.card + 28 + t at hMark
    have hContactLow : r ≤ bareContacts G (J \ H) x := by
      apply card_le_card
      intro z hz
      have hzL := (mem_inter.mp hz).1
      have hzJ := (mem_inter.mp hz).2
      have hzI := mem_of_mem_erase hzL
      have hzNotH : z ∉ H := by
        intro hzH
        have := mem_inter.mpr ⟨hzI, hzH⟩
        rw [hIHigh] at this
        simp at this
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzJ, hzNotH⟩, hOld z hzI⟩
    rw [hJCard'] at hMark
    have hStart : (if m = 0 then 63 else if m = 1 then 74 else 84) + r + delta ≤
        (if m = 0 then 63 else if m = 1 then 74 else 84) + bareContacts G (J \ H) x + delta := by omega
    have hEnd : (if m = 0 then 63 else if m = 1 then 74 else 84) +
        bareContacts G (J \ H) x + delta ≤ 5 * (10 + m) + 28 + t := by omega
    exact hStart.trans hEnd
  have hRank := sole_isolate_private_triple_terminal_rank
    (m := m) (r := r) (t := t) (delta := delta) (highGrade := highGrade)
    hm hmpos hRetained hWidth hDeltaLower hRawFloor hGradeUpper hMarkedBound
  have hmOne : m = 1 := hRank.1
  subst m
  have htExact : t = 5 := hRank.2.1
  have hDeltaCap : delta ≤ 8 := hRank.2.2.1
  have hGradeFloor : 48 ≤ highGrade := hRank.2.2.2
  have hNoSelectedCenter : ∀ z, z ∈ S → z ≠ x := by
    intro z hz he
    subst z
    exact hxOut (mem_inter.mp hz).1
  have hSpokeUnique : ∀ z, z ∈ S → bareContacts G (univ \ H) z ≤ 7 := by
    intro z hz
    exact hUnique z (mem_inter.mp hz).2 (hNoSelectedCenter z hz)
  have hGradeBound : ∀ z, z ∈ S → bareDegree G z ≤
      8 + (8 - bareContacts G (univ \ H) z) := by
    intro z hz
    have hzH := (mem_inter.mp hz).2
    have hb := hHigh z hzH
    have hc := hSpokeUnique z hz
    by_cases hTen : bareDegree G z = 10
    · have ht := hNoT z hzH hTen
      omega
    · omega
  have hProfile := sole_isolate_private_triple_xi_profile
    (grade := bareDegree G) (spoke := bareContacts G (univ \ H))
    (S := S) (by simpa [t] using htExact) hSpokeUnique
    (fun z hz => hHigh z (mem_inter.mp hz).2)
    hGradeBound hDeltaCap hGradeFloor
  have hProfileTypes := hProfile.2.2.1
  have hMarkGrade : ∀ z ∈ H, bareContacts G (univ \ H) z = 8 → bareDegree G z = 8 := by
    intro z hz hc
    by_cases hzx : z = x
    · subst z
      exact hEight
    · have h := hUnique z hz hzx
      omega
  have hGradeDeficit : ∀ z ∈ H,
      bareDegree G z ≤ 8 + (8 - bareContacts G (univ \ H) z) :=
    isolated_mark_grade_le_spoke_deficit hHigh hSpokes hMarkGrade hNoT
  have hStartHighExact : (K ∩ H).card = 3 := by
    have hCount := enlargement_chain_high_count (H := H) hChainB
    change t + ((K ∩ H) \ J).card ≤ (K ∩ H).card + 2 at hCount
    rw [htExact] at hCount
    omega
  have hKHighEq : K ∩ H = A := by
    apply Finset.eq_of_subset_of_card_le hKHighSub
    rw [hAcard]
    exact hStartHighExact.ge
  have hAretained : A ⊆ S := by
    have hCount := enlargement_chain_high_count (H := H) hChainB
    change t + ((K ∩ H) \ J).card ≤ (K ∩ H).card + 2 at hCount
    rw [hStartHighExact, htExact] at hCount
    have hLostHigh : ((K ∩ H) \ J).card = 0 := by omega
    have hSub : K ∩ H ⊆ J := by
      intro z hz
      by_contra hzJ
      have : z ∈ (K ∩ H) \ J := mem_sdiff.mpr ⟨hz, hzJ⟩
      have := card_pos.mpr ⟨z, this⟩
      rw [hLostHigh] at this
      simpa using this
    intro z hz
    have : z ∈ K ∩ H := by rw [hKHighEq]; exact hz
    change z ∈ J ∩ H
    exact mem_inter.mpr ⟨hSub this, (mem_inter.mp this).2⟩
  have hpNotJ : p ∉ J := by
    intro hpJ
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by rw [hAcard]; omega : 0 < A.card)
    have haS : a ∈ S := hAretained ha
    exact hJInd (mem_inter.mp haS).1 hpJ (hAAdj a ha).ne (hAAdj a ha)
  have hABare : ∀ a ∈ A, Bare G a p := by
    intro a ha
    have haS := hAretained ha
    have haH := (mem_inter.mp haS).2
    let N := univ.filter (Bare G a)
    have hOldN : ∀ z, z ∈ N ↔ Bare G a z := by simp [N]
    have hNCard : N.card = bareDegree G a := by simp [N, bareDegree]
    have hNHigh : (N ∩ H).card = bareContacts G H a := by
      apply congrArg Finset.card
      ext z
      simp [N, and_comm]
    have hNLow : (N \ H).card = bareContacts G (univ \ H) a := by
      apply congrArg Finset.card
      ext z
      simp [N, and_comm]
    have hNParts : bareContacts G H a + bareContacts G (univ \ H) a = bareDegree G a := by
      have h := card_inter_add_card_sdiff N H
      rw [hNHigh, hNLow, hNCard] at h
      omega
    have hShape :
        (N.card = 9 ∧ (N ∩ H).card ≤ 2) ∨
        (N.card = 10 ∧ (N ∩ H).card ≤ 4) := by
      rcases hProfileTypes a haS with ⟨hg, hc⟩ | ⟨hg, hc⟩
      · right
        refine ⟨?_, ?_⟩
        · rw [hNCard, hg]
        · rw [hNHigh]
          omega
      · left
        refine ⟨?_, ?_⟩
        · rw [hNCard, hg]
        · rw [hNHigh]
          omega
    have hPure := isolated_spoke_center_pure hH haH hShape hOldN
      hHigh hLow hSpokes hGradeDeficit hMax
      (fun Q _ hQ => ⟨(hFloors Q hQ).2.1, (hFloors Q hQ).2.2.1, (hFloors Q hQ).2.2.2⟩)
    exact hPure p (hAAdj a ha)
  have hTotalUpper : (∑ z ∈ J, bareDegree G z) ≤ 78 := by
    have hLow30 : (∑ z ∈ J \ H, bareDegree G z) ≤ 5 * (J \ H).card := hLowSum
    have hHigh48 : highGrade ≤ 48 := by
      have hProfileUpper : highGrade ≤ 8 * t + delta := by
        dsimp [highGrade, delta]
        calc
          _ ≤ ∑ z ∈ S, (8 + (8 - bareContacts G (univ \ H) z)) :=
            sum_le_sum (fun z hz => hGradeBound z hz)
          _ = 8 * t + delta := by simp [sum_add_distrib, t, delta, Nat.mul_comm]
      rw [htExact] at hProfileUpper
      omega
    have hJLowCard : (J \ H).card = 6 := by
      rw [htExact, hJCard'] at hParts
      omega
    rw [hJLowCard] at hLow30
    omega
  have hRawTerms := hRawStrong
  change 74 + (bareContacts G J x - 2) +
      (∑ z ∈ (H \ J).erase x, (bareContacts G (J ∩ H) z - 2)) +
      (∑ z ∈ (univ \ H) \ J, (bareContacts G J z - 2)) ≤
      ∑ z ∈ J, bareDegree G z at hRawTerms
  have hCenterAtLeast : 6 ≤ bareContacts G J x := by omega
  have hLowExcessZero :
      (∑ z ∈ (univ \ H) \ J, (bareContacts G J z - 2)) = 0 := by omega
  have hpLow : p ∈ (univ \ H) \ J := by
    apply mem_sdiff.mpr
    refine ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, hpNotJ⟩
    intro hpH
    have h := mem_inter.mpr ⟨hp, hpH⟩
    rw [hIHigh] at h
    simp at h
  have hpExcess := Finset.single_le_sum (f := fun z => bareContacts G J z - 2)
    (fun _ _ => Nat.zero_le _) hpLow
  rw [hLowExcessZero] at hpExcess
  have hpContactJ : bareContacts G J p ≤ 2 := by omega
  have hpContact : bareContacts G S p ≤ 2 := by
    have hSub : S.filter (Bare G p) ⊆ J.filter (Bare G p) :=
      filter_subset_filter _ inter_subset_left
    have hCard := card_le_card hSub
    change (S.filter (Bare G p)).card ≤ (J.filter (Bare G p)).card at hCard
    change (S.filter (Bare G p)).card ≤ 2
    change (J.filter (Bare G p)).card ≤ 2 at hpContactJ
    omega
  exact sole_isolate_private_triple_xi_anchor_contradiction hAcard hAretained hABare hpContact

/-- Construct the independent ten directly from three independent ordinary
private holders of one low in the isolated mark's bare eight. The explicit
cross-edge hypothesis says that each holder is private to `p` relative to
the other seven old lows. -/
theorem sole_isolate_private_triple_from_holders_impossible
    {H I A : Finset (Fin n)} {x p : Fin n}
    (hH : H.card = 14) (hx : x ∈ H) (hEight : bareDegree G x = 8)
    (hIso : bareContacts G H x = 0)
    (hIcard : I.card = 8) (hIHigh : I ∩ H = ∅)
    (hOld : ∀ z ∈ I, Bare G x z) (hp : p ∈ I)
    (hAcard : A.card = 3) (hAI : Disjoint A I)
    (hAInd : G.IsIndepSet A) (hAAdj : ∀ z ∈ A, G.Adj z p)
    (hPrivate : ∀ a ∈ A, ∀ z ∈ I.erase p, ¬ G.Adj a z)
    (hLow : ∀ z ∉ H, bareDegree G z ≤ 5)
    (hHigh : ∀ z ∈ H, bareDegree G z ≤ 10)
    (hSpokes : ∀ z ∈ H, bareContacts G (univ \ H) z ≤ 8)
    (hUnique : ∀ z ∈ H, z ≠ x → bareContacts G (univ \ H) z ≤ 7)
    (hNoT : ∀ z ∈ H, bareDegree G z = 10 → bareContacts G (univ \ H) z ≤ 6)
    (hMax : ∀ S : Finset (Fin n), G.IsIndepSet S → S.card ≤ 12)
    (hFloors : ∀ S : Finset (Fin n), OrdinaryLocal G S →
      let pack := ∑ z ∈ univ \ S, min (bareContacts G S z) 2
      (S.card = 9 → 52 ≤ pack) ∧ (S.card = 10 → 63 ≤ pack) ∧
      (S.card = 11 → 74 ≤ pack) ∧ (S.card = 12 → 84 ≤ pack)) : False := by
  classical
  let L := I.erase p
  let K := L ∪ A
  have hLcard : L.card = 7 := by
    dsimp [L]
    rw [card_erase_of_mem hp, hIcard]
  have hLsub : L ⊆ I := erase_subset _ _
  have hLHigh : Disjoint L H := by
    apply Finset.disjoint_left.mpr
    intro z hzL hzH
    have hmem : z ∈ I ∩ H := mem_inter.mpr ⟨hLsub hzL, hzH⟩
    rw [hIHigh] at hmem
    simpa using hmem
  have hLADisj : Disjoint L A := by
    apply Finset.disjoint_left.mpr
    intro z hzL hzA
    exact (Finset.disjoint_left.mp hAI) hzA (hLsub hzL)
  have hKcard : K.card = 10 := by
    dsimp [K]
    rw [card_union_of_disjoint hLADisj, hLcard, hAcard]
  have hKInd : G.IsIndepSet K := by
    intro u hu v hv hne huv
    dsimp [K] at hu hv
    rcases mem_union.mp hu with huL | huA
    · rcases mem_union.mp hv with hvL | hvA
      · have huI := hLsub huL
        have hvI := hLsub hvL
        have hbu := hOld u huI
        have hbv := hOld v hvI
        exact hbu.2 ⟨v, hbv.1.symm, huv.symm⟩
      · exact hPrivate v hvA u huL huv.symm
    · rcases mem_union.mp hv with hvL | hvA
      · exact hPrivate u huA v hvL huv
      · exact hAInd huA hvA hne huv
  have hKHighSub : K ∩ H ⊆ A := by
    dsimp [K]
    intro z hz
    obtain ⟨hzK, hzH⟩ := mem_inter.mp hz
    rcases mem_union.mp hzK with hzL | hzA
    · exact False.elim ((Finset.disjoint_left.mp hLHigh) hzL hzH)
    · exact hzA
  have hAinK : A ⊆ K := by intro z hz; simp [K, L, hz]
  have hKOld : I.erase p ⊆ K := by intro z hz; simp [K, L, hz]
  have hpNotK : p ∉ K := by
    intro hpK
    have hpK' : p ∈ L ∪ A := by simpa [K] using hpK
    rcases mem_union.mp hpK' with hpL | hpA
    · have hNot : p ∉ I.erase p := by simp
      exact hNot hpL
    · have hpI : p ∈ I := hp
      exact (Finset.disjoint_left.mp hAI) hpA hpI
  obtain ⟨J, m, hJInd, hJLocal, hChain⟩ :=
    exists_ordinary_local_after_adjacency_enlargements hKInd
  exact sole_isolate_private_triple_local_xi_impossible
    hH hx hEight hIso hIcard hIHigh hOld hp hAcard hAinK hAAdj
    hKcard hKHighSub hKOld hpNotK hKInd hChain hJInd hJLocal hLow hHigh hSpokes
    hUnique hNoT hMax hFloors

end Erdos151.Order67
