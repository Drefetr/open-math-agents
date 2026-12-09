import Order67ThirteenHighThirteenPEightExcess

/-!
# Counting selected `(10,8)` highs at seven members of `P`

At `|P| = 7`, the exclusive-low floor `F >= 38` forces every maximum independent
thirteen-set to have `t = 6` highs.  At `t = 6` the same set selects at least
five members of `P`: if it selected at most four, the omitted members of `P`
alone would carry at least twelve exclusive lows, while the high bare-degree
sum forces the spoke deficit to be two and the master contact count caps
`F + F_0` at `48`, below `38 + 12`.

This module packages the width count, the deficit dichotomy, the exclusive
contact capacity, and the low-excess master inequality needed for the bound.
The floor `F >= 38` is supplied as the hypothesis `hF`; it is
`P_seven_F_ge_38` from the three-low module.  The internal-contact case
`sum <= 4` is already handled by that floor, so no separate exclusion of it is
needed here.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private theorem bare_symm_count {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
/-- At seven members of `P` and `F >= 38`, every maximum thirteen-set has
exactly six highs. -/
theorem P_seven_width_six
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hF : 38 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    (I ∩ H).card = 6 := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hFbound := exclusive_low_card_le (H := H) (X := P) (I := I)
    hNo14 hLow hPsubH hI hI13
  have hXinter : (P ∩ I).card ≤ (I ∩ H).card := by
    apply card_le_card
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).2, hPsubH (mem_inter.mp hx).1⟩
  have hF' : 38 ≤ (exclusiveLowSet G H P).card := hF
  have hFbound' : (exclusiveLowSet G H P).card ≤
      5 * (13 - (I ∩ H).card) + (P ∩ I).card := hFbound
  have hprof := thirteen_thirteen_profile (G := G) (H := H)
    hG hNo14 hH hAlpha hLow hSpokes hI hI13
  have ht6 : 6 ≤ (I ∩ H).card := hprof.2.1
  have ht13 : (I ∩ H).card ≤ 13 := (card_le_card inter_subset_right).trans_eq hH
  omega

#print axioms P_seven_width_six

open Classical in
/-- At `t = 6`, if a maximum thirteen-set selects at most four members of `P`,
then its spoke deficit is exactly two. -/
theorem P_seven_delta_eq_two_of_selected_le_four
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hw6 : (I ∩ H).card = 6)
    (hi4 : (I ∩ eightTenHighs G H).card ≤ 4) :
    spokeDeficit G H I = 2 := by
  classical
  let P := eightTenHighs G H
  let W := (I ∩ H) \ P
  let d : Fin 67 → ℕ := fun v => 8 - spokes G H v
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hPsubIH : I ∩ P ⊆ I ∩ H := by
    intro x hx
    exact mem_inter.mpr ⟨(mem_inter.mp hx).1, hPsubH (mem_inter.mp hx).2⟩
  have hdec : I ∩ H = (I ∩ P) ∪ W := by
    ext x
    simp only [W, mem_union, mem_inter, mem_sdiff]
    tauto
  have hdisj : Disjoint (I ∩ P) W := by
    apply Finset.disjoint_left.mpr
    intro x hx hxW
    exact (mem_sdiff.mp hxW).2 (mem_inter.mp hx).2
  have hinter : (I ∩ H) ∩ P = I ∩ P := by
    ext x
    simp only [mem_inter]
    tauto
  have hi : (I ∩ P).card = (I ∩ eightTenHighs G H).card := rfl
  have hi6P : (I ∩ eightTenHighs G H).card ≤ 6 := by
    have hle := card_le_card hPsubIH
    omega
  have hWcard : W.card = 6 - (I ∩ P).card := by
    change ((I ∩ H) \ P).card = 6 - (I ∩ P).card
    have hcard := card_sdiff_add_card_inter (I ∩ H) P
    rw [hinter, hw6] at hcard
    omega
  have hi4P : (I ∩ P).card ≤ 4 := by
    rw [hi]
    exact hi4
  have hWge : 2 ≤ W.card := by
    rw [hWcard]
    omega
  have hDelta_le : spokeDeficit G H I ≤ 2 := by
    have h := thirteen_thirteen_spoke_deficit_le (G := G) (H := H)
      hG hNo14 hH hAlpha hLow hSpokes hI hI13
    rw [hw6] at h
    omega
  -- The `P`-members of the selected highs have zero deficit.
  have hPzero (v : Fin 67) (hv : v ∈ I ∩ P) : d v = 0 := by
    have hvP : v ∈ P := (mem_inter.mp hv).2
    have hc : spokes G H v = 8 := (mem_filter.mp hvP).2.1
    simp only [d, hc]
  have hPzeroSum : (∑ v ∈ I ∩ P, d v) = 0 :=
    sum_eq_zero (fun v hv => hPzero v hv)
  have hDelta_def : spokeDeficit G H I = ∑ v ∈ I ∩ H, d v := rfl
  have hsumDelta : (∑ v ∈ W, d v) = spokeDeficit G H I := by
    rw [hDelta_def, hdec, sum_union hdisj, hPzeroSum]
    omega
  have hBhigh : 60 ≤ ∑ v ∈ I ∩ H, bareDegree G v :=
    high_sum_ge_sixty (G := G) (H := H) hG hNo14 hLow hI hI13 hw6
  have hPsum : (∑ v ∈ I ∩ P, bareDegree G v) = 10 * (I ∩ P).card := by
    have hEach : ∀ v ∈ I ∩ P, bareDegree G v = 10 := by
      intro v hv
      exact (mem_filter.mp (mem_inter.mp hv).2).2.2
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul]
    ring
  by_contra hne
  have hDelta1 : spokeDeficit G H I ≤ 1 := by omega
  have hdle (v : Fin 67) (hv : v ∈ W) : d v ≤ 1 := by
    have hmem : v ∈ I ∩ H := (mem_sdiff.mp hv).1
    have hle := Finset.single_le_sum (f := d)
      (fun x _ => Nat.zero_le (d x)) hmem
    rw [← hDelta_def] at hle
    omega
  have hpoint (v : Fin 67) (hv : v ∈ W) :
      bareDegree G v ≤ 9 + d v := by
    have hvIH : v ∈ I ∩ H := (mem_sdiff.mp hv).1
    have hvH : v ∈ H := (mem_inter.mp hvIH).2
    have hvNotP : v ∉ P := (mem_sdiff.mp hv).2
    have hbc := nonP_high_sum_le_seventeen (G := G) (H := H)
      hG hNo14 hH hLow hSpokes hAlpha hQ hvH hvNotP
    have hc : spokes G H v ≤ 8 := hSpokes v hvH
    have hdle' := hdle v hv
    simp only [d] at hdle' ⊢
    omega
  have hWle : (∑ v ∈ W, bareDegree G v) ≤
      9 * W.card + ∑ v ∈ W, d v := by
    have h := sum_le_sum hpoint
    rw [sum_add_distrib, sum_const, smul_eq_mul] at h
    simpa [Nat.mul_comm] using h
  have hBsplit : (∑ v ∈ I ∩ H, bareDegree G v) =
      (∑ v ∈ I ∩ P, bareDegree G v) + ∑ v ∈ W, bareDegree G v := by
    rw [hdec, sum_union hdisj]
  rw [hBsplit, hPsum] at hBhigh
  have hWcard' : W.card = 6 - (I ∩ eightTenHighs G H).card := by
    rw [hWcard, hi]
  have hi4' : (I ∩ eightTenHighs G H).card ≤ 4 := hi4
  omega

#print axioms P_seven_delta_eq_two_of_selected_le_four

open Classical in
/-- At `t = 6`, the selected exclusive lows and the excess at omitted lows
together fit in `2 - Δ`. -/
theorem P_seven_exclusive_capacity
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (_hQ : sevenElevenHighs G H = ∅)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hw6 : (I ∩ H).card = 6) :
    ((exclusiveLowSet G H (eightTenHighs G H)) ∩ I).card +
      (∑ x ∈ (univ \ I) \ H, (bareContacts G I x - 2)) ≤
      2 - spokeDeficit G H I := by
  classical
  let P := eightTenHighs G H
  let K := H \ I
  let EH := ∑ p ∈ K, (bareContacts G I p - 2)
  let EL := ∑ x ∈ (univ \ I) \ H, (bareContacts G I x - 2)
  let d := ∑ v ∈ I ∩ H, spokes G H v
  change ((exclusiveLowSet G H P) ∩ I).card + EL ≤ 2 - spokeDeficit G H I
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hKcard : K.card = 7 := by
    change (H \ I).card = 7
    have hpart := card_sdiff_add_card_inter H I
    have hinter : H ∩ I = I ∩ H := inter_comm H I
    rw [hinter, hw6, hH] at hpart
    omega
  have hKsub : K ⊆ univ \ I := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
  have hKdisj : Disjoint K ((univ \ I) \ H) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx').2 (mem_sdiff.mp hx).1
  have hKunion : K ∪ ((univ \ I) \ H) = univ \ I := by
    ext x
    simp only [K, mem_union, mem_sdiff, mem_univ]
    tauto
  have hEsplit : outsiderExcess G I = EH + EL := by
    unfold outsiderExcess EH EL
    conv_lhs => rw [← hKunion]
    exact sum_union hKdisj
  -- the spoke total
  have hd_add : spokeDeficit G H I + d = 48 := by
    unfold spokeDeficit d
    rw [← sum_add_distrib]
    have hpoint : ∀ v ∈ I ∩ H, (8 - spokes G H v) + spokes G H v = 8 := by
      intro v hv
      exact Nat.sub_add_cancel (hSpokes v (mem_inter.mp hv).2)
    rw [sum_congr rfl hpoint, sum_const, smul_eq_mul, hw6]
  have hDelta_le : spokeDeficit G H I ≤ 2 := by
    have h := thirteen_thirteen_spoke_deficit_le (G := G) (H := H)
      hG hNo14 hH hAlpha hLow hSpokes hI hI13
    rw [hw6] at h
    omega
  -- high bare sum
  have hLIcard : (I \ H).card = 7 := by
    have h := card_sdiff_add_card_inter I H
    rw [hI13] at h
    have hIH : (I ∩ H).card = 6 := hw6
    rw [hIH] at h
    omega
  have hlowle : (∑ v ∈ I \ H, bareDegree G v) ≤ 35 := by
    have hEach : ∀ v ∈ I \ H, bareDegree G v ≤ 5 :=
      fun v hv => hLow v (mem_sdiff.mp hv).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hLIcard] at h
    omega
  have hIsplit : (∑ y ∈ I, bareDegree G y) =
      (∑ v ∈ I ∩ H, bareDegree G v) + ∑ v ∈ I \ H, bareDegree G v := by
    have hdisj : Disjoint (I ∩ H) (I \ H) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact (mem_sdiff.mp hx').2 (mem_inter.mp hx).2
    have hunion : (I ∩ H) ∪ (I \ H) = I := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    conv_lhs => rw [← hunion]
    exact sum_union hdisj
  have hEtot := outsiderExcess_add_95_le (G := G) hNo14 hI hI13
  have hBH : 60 + outsiderExcess G I ≤ ∑ v ∈ I ∩ H, bareDegree G v := by
    rw [hIsplit] at hEtot
    omega
  -- selected high contacts to `K`
  have hzero (v : Fin 67) (hv : v ∈ I ∩ H) : bareContacts G (I ∩ H) v = 0 := by
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxIH, hxv⟩ := mem_filter.mp hx
    exact hI (mem_inter.mp hv).1 (mem_inter.mp hxIH).1 hxv.1.ne hxv.1
  have hcK (v : Fin 67) (hv : v ∈ I ∩ H) :
      bareContacts G K v = bareDegree G v - spokes G H v := by
    have hdisj1 : Disjoint (I ∩ H) K := by
      apply Finset.disjoint_left.mpr
      intro x hx hxk
      exact (mem_sdiff.mp hxk).2 (mem_inter.mp hx).1
    have hunion1 : (I ∩ H) ∪ K = H := by
      ext x
      simp only [K, mem_union, mem_inter, mem_sdiff]
      tauto
    have hpart := bareContacts_union_disjoint (G := G) hdisj1 v
    rw [hunion1, hzero v hv] at hpart
    have hpart2 := bareContacts_partition (G := G) (I := univ) (H := H) v
    have hsp : bareContacts G (univ \ H) v = spokes G H v := rfl
    have hhi : bareContacts G (univ ∩ H) v = bareContacts G H v := by rw [univ_inter]
    have hdeg : bareContacts G univ v = bareDegree G v := rfl
    omega
  have hsumK : (∑ v ∈ I ∩ H, bareContacts G K v) =
      (∑ v ∈ I ∩ H, bareDegree G v) - d := by
    simp only [d]
    rw [sum_congr rfl (fun v hv => hcK v hv)]
    rw [Finset.sum_tsub_distrib]
    intro v hv
    have hpart2 := bareContacts_partition (G := G) (I := univ) (H := H) v
    have hsp : bareContacts G (univ \ H) v = spokes G H v := rfl
    have hhi : bareContacts G (univ ∩ H) v = bareContacts G H v := by rw [univ_inter]
    have hdeg : bareContacts G univ v = bareDegree G v := rfl
    omega
  -- upper bound through `K`
  have hupper : (∑ p ∈ K, bareContacts G I p) ≤ 14 + EH := by
    have hle : (∑ p ∈ K, bareContacts G I p) ≤
        ∑ p ∈ K, (2 + (bareContacts G I p - 2)) := by
      apply sum_le_sum
      intro p _
      omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, hKcard] at hle
    exact hle.trans_eq (by simp only [EH])
  have htotEq : (∑ p ∈ K, bareContacts G I p) =
      (∑ p ∈ K, bareContacts G (I ∩ H) p) +
        (∑ p ∈ K, bareContacts G (I \ H) p) := by
    have hdisj : Disjoint (I ∩ H) (I \ H) := by
      apply Finset.disjoint_left.mpr
      intro x hx hx'
      exact (mem_sdiff.mp hx').2 (mem_inter.mp hx).2
    have hunion : (I ∩ H) ∪ (I \ H) = I := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    have hpoint : ∀ p, bareContacts G I p =
        bareContacts G (I ∩ H) p + bareContacts G (I \ H) p := by
      intro p
      rw [← bareContacts_union_disjoint (G := G) hdisj p, hunion]
    rw [sum_congr rfl (fun p _ => hpoint p), sum_add_distrib]
  have hcomm : (∑ p ∈ K, bareContacts G (I ∩ H) p) =
      ∑ v ∈ I ∩ H, bareContacts G K v := sum_bareContacts_comm K (I ∩ H)
  -- selected exclusive lows are covered by omitted highs
  have he_le : ((exclusiveLowSet G H P) ∩ I).card ≤
      ∑ p ∈ K, bareContacts G (I \ H) p := by
    have hsub : (exclusiveLowSet G H P) ∩ I ⊆ I \ H := by
      intro x hx
      obtain ⟨hxExc, hxI⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp (exclusiveLowSet_subset_lows hxExc)).2⟩
    have hcov : ∀ x ∈ (exclusiveLowSet G H P) ∩ I,
        ∃ p ∈ K, x ∈ (I \ H).filter (Bare G p) := by
      intro x hx
      obtain ⟨hxExc, hxI⟩ := mem_inter.mp hx
      obtain ⟨hxNotH, p, hpP, hpx, _huniq⟩ := mem_exclusiveLowSet.mp hxExc
      have hpNotI : p ∉ I := by
        intro hpI
        exact hI hpI hxI hpx.1.ne hpx.1
      refine ⟨p, mem_sdiff.mpr ⟨hPsubH hpP, hpNotI⟩, ?_⟩
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxI, hxNotH⟩, hpx⟩
    have hsubUnion : (exclusiveLowSet G H P) ∩ I ⊆
        K.biUnion (fun p => (I \ H).filter (Bare G p)) := by
      intro x hx
      obtain ⟨p, hpK, hxp⟩ := hcov x hx
      exact mem_biUnion.mpr ⟨p, hpK, hxp⟩
    have hcard := card_le_card hsubUnion
    have hbi := Finset.card_biUnion_le (s := K)
      (t := fun p => (I \ H).filter (Bare G p))
    have hsumEq : (∑ p ∈ K, ((I \ H).filter (Bare G p)).card) =
        ∑ p ∈ K, bareContacts G (I \ H) p := rfl
    rw [hsumEq] at hbi
    exact hcard.trans hbi
  -- combine
  have hlower : 12 + spokeDeficit G H I + outsiderExcess G I ≤
      ∑ v ∈ I ∩ H, bareContacts G K v := by
    rw [hsumK]
    omega
  have hupper2 : (∑ v ∈ I ∩ H, bareContacts G K v) ≤
      14 + EH - ((exclusiveLowSet G H P) ∩ I).card := by
    rw [← hcomm]
    omega
  have he_le : ((exclusiveLowSet G H P) ∩ I).card ≤ 14 + EH := by
    by_contra hgt
    push Not at hgt
    rw [Nat.sub_eq_zero_of_le (le_of_lt hgt)] at hupper2
    omega
  have hsumle : 12 + spokeDeficit G H I + outsiderExcess G I +
      ((exclusiveLowSet G H P) ∩ I).card ≤ 14 + EH := by
    calc
      12 + spokeDeficit G H I + outsiderExcess G I +
          ((exclusiveLowSet G H P) ∩ I).card
          ≤ (∑ v ∈ I ∩ H, bareContacts G K v) +
              ((exclusiveLowSet G H P) ∩ I).card := by omega
      _ ≤ (14 + EH - ((exclusiveLowSet G H P) ∩ I).card) +
              ((exclusiveLowSet G H P) ∩ I).card := by omega
      _ = 14 + EH := Nat.sub_add_cancel he_le
  have hcore : ((exclusiveLowSet G H P) ∩ I).card + EL +
      spokeDeficit G H I ≤ 2 := by
    rw [hEsplit] at hsumle
    omega
  omega

#print axioms P_seven_exclusive_capacity

open Classical in
/-- The master contact inequality with the excess only at omitted lows. -/
theorem P_seven_master_low
    (hH : H.card = 13)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hWidth : (I ∩ H).card = 6)
    (hF47 : (exclusiveLowSet G H (eightTenHighs G H)).card ≤ 47) :
    (exclusiveLowSet G H (eightTenHighs G H)).card +
      (∑ p ∈ (eightTenHighs G H) \ I, (exclusiveLows G H p).card) +
      (∑ v ∈ I ∩ H, spokes G H v) ≤
        94 + 2 * ((exclusiveLowSet G H (eightTenHighs G H)) ∩ I).card +
          (∑ x ∈ (univ \ I) \ H, (bareContacts G I x - 2)) := by
  classical
  let P := eightTenHighs G H
  let Exc := exclusiveLowSet G H P
  let L := lows H
  let Rest := L \ Exc
  let R2 := Rest \ I
  let f : Fin 67 → ℕ := fun x => bareContacts G (I ∩ H) x
  let EL := ∑ x ∈ (univ \ I) \ H, (bareContacts G I x - 2)
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hFlem : Exc.card ≤ 47 := hF47
  have hExclows : Exc ⊆ L := exclusiveLowSet_subset_lows
  have hHlows : L.card = 54 := by
    have : L = univ \ H := rfl
    rw [this, card_sdiff_of_subset (subset_univ H), card_univ, Fintype.card_fin, hH]
  have hExceq : Exc = P.biUnion (fun p => exclusiveLows G H p) :=
    exclusiveLowSet_eq_biUnion hPsubH
  have hdisj : (P : Set (Fin 67)).PairwiseDisjoint (fun p => exclusiveLows G H p) := by
    intro a ha b hb hne
    exact exclusiveLows_disjoint hne (hPsubH ha) (hPsubH hb)
  have hd : (∑ v ∈ I ∩ H, spokes G H v) = ∑ x ∈ L, f x := by
    have hsp : (∑ v ∈ I ∩ H, spokes G H v) =
        ∑ v ∈ I ∩ H, bareContacts G L v := rfl
    rw [hsp]
    exact sum_bareContacts_comm (I ∩ H) L
  have hA : (∑ x ∈ Exc, f x) =
      Exc.card - ∑ p ∈ P \ I, (exclusiveLows G H p).card := by
    rw [hExceq, sum_biUnion hdisj]
    have hstep : ∀ p ∈ P, (∑ x ∈ exclusiveLows G H p, f x) =
        if p ∈ I then (exclusiveLows G H p).card else 0 := by
      intro p hp
      by_cases hpI : p ∈ I
      · rw [if_pos hpI]
        rw [sum_congr rfl (fun x hx => exclusiveLows_contacts hI hH hp hx)]
        rw [sum_const, smul_eq_mul, if_pos hpI, mul_one]
      · rw [if_neg hpI]
        rw [sum_congr rfl (fun x hx => exclusiveLows_contacts hI hH hp hx)]
        simp [hpI]
    rw [sum_congr rfl hstep, ← Finset.sum_filter]
    have hPF : P.filter (fun p => p ∈ I) = P ∩ I := by
      ext x
      simp only [mem_filter, mem_inter]
    rw [hPF]
    have hFsum : (P.biUnion (fun p => exclusiveLows G H p)).card =
        ∑ p ∈ P, (exclusiveLows G H p).card := card_biUnion hdisj
    have hsplit := Finset.sum_sdiff (f := fun p => (exclusiveLows G H p).card)
      (show P ∩ I ⊆ P from inter_subset_left)
    have hdiff : P \ (P ∩ I) = P \ I := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hdiff] at hsplit
    omega
  have hExcCard : Exc.card = ∑ p ∈ P, (exclusiveLows G H p).card := by
    rw [hExceq, card_biUnion hdisj]
  have hR2eq : R2 = (L \ I) \ Exc := by
    ext x
    simp only [R2, Rest, mem_sdiff]
    tauto
  have hLIncard : (L \ I).card = 47 := by
    have hpart := card_sdiff_add_card_inter L I
    have hLI : (L ∩ I).card = 7 := by
      have heq : L ∩ I = I \ H := by
        ext x
        simp only [L, lows, mem_inter, mem_sdiff, mem_univ]
        tauto
      rw [heq]
      have := card_sdiff_add_card_inter I H
      omega
    rw [hLI, hHlows] at hpart
    omega
  have hR2card : R2.card = 47 - Exc.card + (Exc ∩ I).card := by
    have hee : (Exc ∩ I).card ≤ Exc.card := card_le_card (inter_subset_left : Exc ∩ I ⊆ Exc)
    rw [hR2eq]
    have hcard := card_sdiff_add_card_inter (L \ I) Exc
    have hinter : (L \ I) ∩ Exc = Exc \ I := by
      ext x
      simp only [mem_inter, mem_sdiff]
      constructor
      · rintro ⟨⟨hxL, hxI⟩, hxE⟩
        exact ⟨hxE, hxI⟩
      · rintro ⟨hxE, hxI⟩
        exact ⟨⟨hExclows hxE, hxI⟩, hxE⟩
    rw [hinter] at hcard
    have hExcIcard : (Exc \ I).card = Exc.card - (Exc ∩ I).card := by
      have := card_sdiff_add_card_inter Exc I
      omega
    rw [hExcIcard, hLIncard] at hcard
    omega
  have hR2sub : R2 ⊆ (univ \ I) \ H := by
    intro x hx
    have hxR : x ∈ Rest := (mem_sdiff.mp hx).1
    have hxL : x ∈ L := (mem_sdiff.mp hxR).1
    have hxI : x ∉ I := (mem_sdiff.mp hx).2
    have hxNotH : x ∉ H := by
      have : x ∈ lows H := hxL
      simpa [lows] using this
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hxI⟩, hxNotH⟩
  have hB : (∑ x ∈ R2, f x) ≤ 2 * R2.card + EL := by
    have hle : (∑ x ∈ R2, f x) ≤ ∑ x ∈ R2, bareContacts G I x := by
      apply sum_le_sum
      intro x hx
      apply card_le_card
      intro y hy
      exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hy).1).1, (mem_filter.mp hy).2⟩
    have hpoint : ∀ x ∈ R2, bareContacts G I x ≤
        2 + (bareContacts G I x - 2) := by
      intro x hx
      omega
    have hsum := sum_le_sum hpoint
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hsum
    have hexc : (∑ x ∈ R2, (bareContacts G I x - 2)) ≤ EL := by
      exact sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G I x - 2)
        hR2sub (fun _ _ _ => Nat.zero_le _)
    omega
  have hRestIzero : (∑ x ∈ Rest ∩ I, f x) = 0 := by
    apply sum_eq_zero
    intro x hx
    obtain ⟨hxRest, hxI⟩ := mem_inter.mp hx
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyIH, hyx⟩ := mem_filter.mp hy
    exact hI hxI (mem_inter.mp hyIH).1 hyx.1.ne hyx.1
  have hRestSplit : (∑ x ∈ Rest, f x) = ∑ x ∈ R2, f x := by
    have hsub : Rest ∩ I ⊆ Rest := inter_subset_left
    have hs := Finset.sum_sdiff (f := f) hsub
    have heq : Rest \ (Rest ∩ I) = R2 := by
      ext x
      simp only [R2, mem_sdiff, mem_inter]
      tauto
    rw [heq, hRestIzero, add_zero] at hs
    exact hs.symm
  have hLowSplit : (∑ x ∈ L, f x) = (∑ x ∈ Exc, f x) + (∑ x ∈ Rest, f x) := by
    have hRestdef : Rest = L \ Exc := rfl
    have hs := Finset.sum_sdiff (f := f) hExclows
    rw [hRestdef, ← hs, add_comm]
  have hdSplit : (∑ v ∈ I ∩ H, spokes G H v) = (∑ x ∈ Exc, f x) + ∑ x ∈ R2, f x := by
    rw [hd, hLowSplit, hRestSplit]
  have hF0le : (∑ p ∈ P \ I, (exclusiveLows G H p).card) ≤ Exc.card := by
    rw [hExcCard]
    have hsub : P \ I ⊆ P := sdiff_subset
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => Nat.zero_le _)
  change Exc.card + (∑ p ∈ P \ I, (exclusiveLows G H p).card) +
      (∑ v ∈ I ∩ H, spokes G H v) ≤ 94 + 2 * (Exc ∩ I).card + EL
  have hFsum47 : (∑ p ∈ P, (exclusiveLows G H p).card) ≤ 47 := by
    rw [← hExcCard]
    exact hF47
  rw [hExcCard] at hR2card ⊢
  omega

#print axioms P_seven_master_low

open Classical in
/-- The selected high spokes total `48 - Δ`. -/
private theorem P_seven_spoke_sum
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8)
    {I : Finset (Fin 67)} (hw6 : (I ∩ H).card = 6) :
    spokeDeficit G H I + ∑ v ∈ I ∩ H, spokes G H v = 48 := by
  classical
  unfold spokeDeficit
  rw [← sum_add_distrib]
  have hpoint : ∀ v ∈ I ∩ H, (8 - spokes G H v) + spokes G H v = 8 := by
    intro v hv
    exact Nat.sub_add_cancel (hSpokes v (mem_inter.mp hv).2)
  rw [sum_congr rfl hpoint, sum_const, smul_eq_mul, hw6]

open Classical in
/-- At seven members of `P` and `F >= 38`, every maximum thirteen-set selects at
least five members of `P`. -/
theorem P_seven_selected_ge_five
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hP : (eightTenHighs G H).card = 7)
    (hF : 38 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    5 ≤ (I ∩ eightTenHighs G H).card := by
  classical
  let P := eightTenHighs G H
  have hw6 : (I ∩ H).card = 6 :=
    P_seven_width_six (G := G) (H := H) hG hNo14 hH hLow hSpokes hAlpha hF hI hI13
  by_contra hlt
  push Not at hlt
  have hi4 : (I ∩ P).card ≤ 4 := by
    change (I ∩ eightTenHighs G H).card ≤ 4
    omega
  have hi4' : (I ∩ eightTenHighs G H).card ≤ 4 := by omega
  have hDelta2 : spokeDeficit G H I = 2 :=
    P_seven_delta_eq_two_of_selected_le_four (G := G) (H := H)
      hG hNo14 hH hLow hSpokes hAlpha hQ hI hI13 hw6 hi4'
  have hF47 : (exclusiveLowSet G H P).card ≤ 47 :=
    (exclusive_lowSet_P_card_le_41 (G := G) (H := H)
      hG hNo14 hH hLow hSpokes hAlpha).trans (by norm_num)
  have hmaster := P_seven_master_low (G := G) (H := H)
    hH hI hI13 hw6 hF47
  have hcap := P_seven_exclusive_capacity (G := G) (H := H)
    hG hNo14 hH hLow hSpokes hAlpha hQ hI hI13 hw6
  have hcap0 : ((exclusiveLowSet G H P) ∩ I).card +
      (∑ x ∈ (univ \ I) \ H, (bareContacts G I x - 2)) ≤ 0 := by
    simpa only [P, hDelta2] using hcap
  have he0 : ((exclusiveLowSet G H P) ∩ I).card = 0 := by omega
  have hEL0 : (∑ x ∈ (univ \ I) \ H, (bareContacts G I x - 2)) = 0 := by omega
  have hspoke := P_seven_spoke_sum (G := G) (H := H) hSpokes hw6
  have hd46 : (∑ v ∈ I ∩ H, spokes G H v) = 46 := by omega
  -- the lower bound `F_0 >= 12`
  have hOcard : (P \ I).card = 7 - (I ∩ eightTenHighs G H).card := by
    have hPeq : P \ I = P \ (I ∩ P) := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hPeq, card_sdiff_of_subset (show I ∩ P ⊆ P from inter_subset_right)]
    rw [hP]
  have hF0ge : 12 ≤ ∑ p ∈ P \ I, (exclusiveLows G H p).card := by
    have hEach : ∀ p ∈ P \ I, 4 ≤ (exclusiveLows G H p).card := by
      intro p hp
      obtain ⟨I', T⟩ := eight_ten_thirteen_terminal (G := G) (H := H)
        hG hNo14 hH hLow hSpokes hAlpha.le (mem_sdiff.mp hp).1
      exact (Nat.le_add_right 4 (spokeDeficit G H I')).trans T.exclusiveCount
    have hsum := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hOcard] at hsum
    omega
  have hF' : 38 ≤ (exclusiveLowSet G H P).card := by simpa only [P] using hF
  have hF0ge' : 12 ≤ ∑ p ∈ eightTenHighs G H \ I,
      (exclusiveLows G H p).card := by simpa only [P] using hF0ge
  have hmasterP := by simpa only [P] using hmaster
  have hmaster' : (exclusiveLowSet G H P).card +
      (∑ p ∈ P \ I, (exclusiveLows G H p).card) ≤ 48 := by
    rw [he0, hEL0, hd46] at hmasterP
    omega
  omega

#print axioms P_seven_width_six
#print axioms P_seven_delta_eq_two_of_selected_le_four
#print axioms P_seven_exclusive_capacity
#print axioms P_seven_master_low
#print axioms P_seven_selected_ge_five

end Erdos151.Order67.ThirteenHighThirteen
