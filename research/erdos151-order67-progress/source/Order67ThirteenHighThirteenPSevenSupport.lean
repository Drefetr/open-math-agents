import Order67ThirteenHighThirteenPEightMaster
import Order67ThirteenHighThirteenPPure

/-!
# High-support facts at seven `(10,8)` highs

At `|P| = 7`, a maximum thirteen-set with five selected members of
`P = (10,8)` has exactly one further high `w` outside `P`.  The high bare
degree sum forces `b_w >= 10`, the spoke deficit cap forces `c_w >= 6`, and
the exclusion of the `(11,7)` and `(8,10)` types leaves the three profiles

  `R = (c,b) = (7,10)`, `T0 = (6,10)`, `T1 = (6,11)`.

For `R` and `T0` the raw degree bound `95` forces the total outsider excess to
vanish, while for `T1` the raw bound `96` gives excess at most one.

At a vertex `u` isolated in `G[P]`, every order-twelve terminal retains the two
high neighbours of `u`; both lie outside `P`.  Those two exterior highs are of
type `R,R` or `T1,Z`.  The terminal has spoke deficit two, no marked shortage
and no remaining excess, hence every other omitted high receives exactly two
bare high contacts from the selected six highs.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private theorem bare_symm_support {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

/-! ## The three profiles of the lone outside high -/

open Classical in
/-- The `R = (7,10)` profile. -/
def IsRHigh (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) : Prop :=
  bareDegree G v = 10 ∧ spokes G H v = 7

open Classical in
/-- The `T0 = (6,10)` profile. -/
def IsT0High (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) : Prop :=
  bareDegree G v = 10 ∧ spokes G H v = 6

open Classical in
/-- The `T1 = (6,11)` profile. -/
def IsT1High (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) : Prop :=
  bareDegree G v = 11 ∧ spokes G H v = 6

open Classical in
/-- The `Z = (8,9)` profile. -/
def IsZHigh (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) : Prop :=
  bareDegree G v = 9 ∧ spokes G H v = 8

open Classical in
/-- An `i = 5` maximum thirteen-set has exactly one selected high outside `P`. -/
theorem P_seven_i_five_outside
    {I : Finset (Fin 67)}
    (hi5 : (I ∩ eightTenHighs G H).card = 5)
    (hw6 : (I ∩ H).card = 6) :
    ∃ w : Fin 67, w ∈ (I ∩ H) \ eightTenHighs G H ∧
      I ∩ H = (I ∩ eightTenHighs G H) ∪ {w} := by
  classical
  let P := eightTenHighs G H
  let W := (I ∩ H) \ P
  have hi5' : (I ∩ P).card = 5 := hi5
  have hW1 : W.card = 1 := by
    have hPeq : (I ∩ H) \ P = (I ∩ H) \ (I ∩ P) := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    have hsub : I ∩ P ⊆ I ∩ H := inter_subset_inter_left
      (show P ⊆ H from fun v hv => (mem_filter.mp hv).1)
    rw [show W = (I ∩ H) \ P from rfl, hPeq, card_sdiff_of_subset hsub]
    omega
  obtain ⟨w, hWw⟩ := Finset.card_eq_one.mp hW1
  have hwW : w ∈ W := by rw [hWw]; simp
  refine ⟨w, hwW, ?_⟩
  ext x
  constructor
  · intro hx
    by_cases hxP : x ∈ P
    · exact mem_union_left _ (mem_inter.mpr ⟨(mem_inter.mp hx).1, hxP⟩)
    · have hxW : x ∈ W := mem_sdiff.mpr ⟨hx, hxP⟩
      rw [hWw] at hxW
      exact mem_union_right _ hxW
  · intro hx
    rcases mem_union.mp hx with hx | hx
    · exact mem_inter.mpr ⟨(mem_inter.mp hx).1,
        (mem_filter.mp (mem_inter.mp hx).2).1⟩
    · rw [mem_singleton.mp hx]
      exact (mem_sdiff.mp hwW).1

open Classical in
/-- The `i = 5` outside high is of type `R`, `T0` or `T1`. -/
theorem P_seven_i_five_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (_hI13 : I.card = 13)
    (hi5 : (I ∩ eightTenHighs G H).card = 5)
    (hw6 : (I ∩ H).card = 6) :
    ∃ w : Fin 67, w ∈ (I ∩ H) \ eightTenHighs G H ∧
      I ∩ H = (I ∩ eightTenHighs G H) ∪ {w} ∧
      (IsRHigh G H w ∨ IsT0High G H w ∨ IsT1High G H w) := by
  classical
  let P := eightTenHighs G H
  let W := (I ∩ H) \ P
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hi5' : (I ∩ P).card = 5 := hi5
  obtain ⟨w, hwW, hdec⟩ := P_seven_i_five_outside (G := G) (H := H) hi5 hw6
  have hwIH : w ∈ I ∩ H := (mem_sdiff.mp hwW).1
  have hwNotP : w ∉ P := (mem_sdiff.mp hwW).2
  have hwI : w ∈ I := (mem_inter.mp hwIH).1
  have hwH : w ∈ H := (mem_inter.mp hwIH).2
  have hIHdisj : Disjoint (I ∩ P) {w} := by
    apply Finset.disjoint_left.mpr
    intro x hx hxw
    exact hwNotP (mem_singleton.mp hxw ▸ (mem_inter.mp hx).2)
  -- degree lower bound
  have hbge : 10 ≤ bareDegree G w := by
    have hsum := high_sum_ge_sixty hG hNo14 hLow hI (by omega) hw6
    rw [hdec, sum_union hIHdisj, sum_singleton] at hsum
    have hPsum : (∑ v ∈ I ∩ P, bareDegree G v) = 50 := by
      have hEach : ∀ v ∈ I ∩ P, bareDegree G v = 10 := by
        intro v hv
        exact (mem_filter.mp (mem_inter.mp hv).2).2.2
      rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hi5']
    rw [hPsum] at hsum
    omega
  -- spoke lower bound
  have hcge : 6 ≤ spokes G H w := by
    have hdef := thirteen_thirteen_spoke_deficit_le hG hNo14 hH hAlpha hLow hSpokes hI (by omega)
    change (∑ v ∈ I ∩ H, (8 - spokes G H v)) ≤ (I ∩ H).card - 4 at hdef
    have hPzero : (∑ v ∈ I ∩ P, (8 - spokes G H v)) = 0 := by
      have hEach : ∀ v ∈ I ∩ P, (8 - spokes G H v) = 0 := by
        intro v hv
        have := (mem_filter.mp (mem_inter.mp hv).2).2.1
        omega
      rw [sum_congr rfl hEach]
      simp
    have hsum_eq : (∑ v ∈ I ∩ H, (8 - spokes G H v)) = (8 - spokes G H w) := by
      rw [hdec, sum_union hIHdisj, sum_singleton, hPzero]
      simp
    rw [hsum_eq, hw6] at hdef
    omega
  have hbc : bareDegree G w + spokes G H w ≤ 18 := by
    let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
    exact c.grade_add_spokes_le_eighteen hAlpha.le hwH
  have hb13 : bareDegree G w ≤ 13 :=
    (bare_degree_le_independence_number G w).trans hAlpha.le
  have hbne12 : bareDegree G w ≠ 12 := by
    intro h12
    have := thirteen_thirteen_grade_twelve_spokes_le_five hG hNo14 hH hLow hSpokes
      hAlpha.le hwH h12
    omega
  refine ⟨w, hwW, hdec, ?_⟩
  by_cases hb11 : bareDegree G w = 11
  · have hcle7 : spokes G H w ≤ 7 := by omega
    have hcne7 : spokes G H w ≠ 7 := by
      intro h7
      have hwQ : w ∈ sevenElevenHighs G H := by
        rw [show sevenElevenHighs G H =
          H.filter (fun v => spokes G H v = 7 ∧ bareDegree G v = 11) from rfl]
        exact mem_filter.mpr ⟨hwH, h7, hb11⟩
      rw [hQ] at hwQ
      simp at hwQ
    have hc6 : spokes G H w = 6 := by omega
    exact Or.inr (Or.inr ⟨hb11, hc6⟩)
  · have hb10 : bareDegree G w = 10 := by omega
    by_cases hc7 : spokes G H w = 7
    · exact Or.inl ⟨hb10, hc7⟩
    · have hc6 : spokes G H w = 6 := by
        have hcle8 : spokes G H w ≤ 8 := hSpokes w hwH
        have hcne8 : spokes G H w ≠ 8 := by
          intro h8
          exact hwNotP (mem_filter.mpr ⟨hwH, h8, hb10⟩)
        omega
      exact Or.inr (Or.inl ⟨hb10, hc6⟩)

open Classical in
/-- The `i = 5` outside high has total excess at most `b_w - 10`. -/
theorem P_seven_i_five_excess_le
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi5 : (I ∩ eightTenHighs G H).card = 5)
    (hw6 : (I ∩ H).card = 6)
    {w : Fin 67} (hwW : w ∈ (I ∩ H) \ eightTenHighs G H)
    (hdec : I ∩ H = (I ∩ eightTenHighs G H) ∪ {w}) :
    outsiderExcess G I ≤ bareDegree G w - 10 := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hi5' : (I ∩ P).card = 5 := hi5
  have hIHdisj : Disjoint (I ∩ P) {w} := by
    apply Finset.disjoint_left.mpr
    intro x hx hxw
    exact (mem_sdiff.mp hwW).2 (mem_singleton.mp hxw ▸ (mem_inter.mp hx).2)
  have hBle : (∑ y ∈ I, bareDegree G y) ≤ 85 + bareDegree G w := by
    have hsplit := Finset.sum_sdiff (f := fun y => bareDegree G y)
      (show I ∩ H ⊆ I from inter_subset_left)
    have hHI : I \ (I ∩ H) = I \ H := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hHI] at hsplit
    rw [hdec, sum_union hIHdisj, sum_singleton] at hsplit
    have hPsum : (∑ v ∈ I ∩ P, bareDegree G v) = 50 := by
      have hEach : ∀ v ∈ I ∩ P, bareDegree G v = 10 := by
        intro v hv
        exact (mem_filter.mp (mem_inter.mp hv).2).2.2
      rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hi5']
    have hLI : (I \ H).card = 7 := by
      have := card_sdiff_add_card_inter I H
      omega
    have hlow : (∑ v ∈ I \ H, bareDegree G v) ≤ 35 := by
      have hEach : ∀ v ∈ I \ H, bareDegree G v ≤ 5 := fun v hv => hLow v (mem_sdiff.mp hv).2
      have hsum := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, hLI] at hsum
      exact hsum
    omega
  have h1 := outsiderExcess_add_95_le hNo14 hI hI13
  omega

open Classical in
/-- For type `R` or `T0` the outsider excess vanishes. -/
theorem P_seven_i_five_excess_zero_of_bare_ten
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi5 : (I ∩ eightTenHighs G H).card = 5)
    (hw6 : (I ∩ H).card = 6)
    {w : Fin 67} (hwW : w ∈ (I ∩ H) \ eightTenHighs G H)
    (hdec : I ∩ H = (I ∩ eightTenHighs G H) ∪ {w})
    (hb : bareDegree G w = 10) :
    outsiderExcess G I = 0 := by
  have h := P_seven_i_five_excess_le (G := G) (H := H) hNo14 hLow hI hI13 hi5 hw6 hwW hdec
  omega

open Classical in
/-- For type `T1` the outsider excess is at most one. -/
theorem P_seven_i_five_excess_le_one_of_bare_eleven
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi5 : (I ∩ eightTenHighs G H).card = 5)
    (hw6 : (I ∩ H).card = 6)
    {w : Fin 67} (hwW : w ∈ (I ∩ H) \ eightTenHighs G H)
    (hdec : I ∩ H = (I ∩ eightTenHighs G H) ∪ {w})
    (hb : bareDegree G w = 11) :
    outsiderExcess G I ≤ 1 := by
  have h := P_seven_i_five_excess_le (G := G) (H := H) hNo14 hLow hI hI13 hi5 hw6 hwW hdec
  omega

open Classical in
/-- The high bare crossings to the seven omitted highs force the selected
exclusive low count. -/
theorem P_seven_i_five_exclusive_selected_le
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (_hAlpha : G.indepNum = 13)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (_hI13 : I.card = 13)
    (hi5 : (I ∩ eightTenHighs G H).card = 5)
    (hw6 : (I ∩ H).card = 6)
    {w : Fin 67} (hwW : w ∈ (I ∩ H) \ eightTenHighs G H)
    (hdec : I ∩ H = (I ∩ eightTenHighs G H) ∪ {w}) :
    10 + (bareDegree G w - spokes G H w) +
        ((exclusiveLowSet G H (eightTenHighs G H)) ∩ I).card ≤
      14 + outsiderExcess G I := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hi5' : (I ∩ P).card = 5 := hi5
  have hIHdisj : Disjoint (I ∩ P) {w} := by
    apply Finset.disjoint_left.mpr
    intro x hx hxw
    exact (mem_sdiff.mp hwW).2 (mem_singleton.mp hxw ▸ (mem_inter.mp hx).2)
  let K := H \ I
  have hKcard : K.card = 7 := by
    change (H \ I).card = 7
    have hpart := card_sdiff_add_card_inter H I
    have hinter : H ∩ I = I ∩ H := inter_comm H I
    rw [hinter, hw6, hH] at hpart
    omega
  have hKsub : K ⊆ univ \ I := by
    intro x hx
    exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
  have hupper : (∑ p ∈ K, bareContacts G I p) ≤ 14 + outsiderExcess G I := by
    have hle : (∑ p ∈ K, bareContacts G I p) ≤
        ∑ p ∈ K, (2 + (bareContacts G I p - 2)) := by
      apply sum_le_sum
      intro p hp
      omega
    rw [sum_add_distrib, sum_const, smul_eq_mul, hKcard] at hle
    have hexc : (∑ p ∈ K, (bareContacts G I p - 2)) ≤ outsiderExcess G I :=
      sum_le_sum_of_subset_of_nonneg (f := fun p => bareContacts G I p - 2) hKsub
        (fun _ _ _ => Nat.zero_le _)
    omega
  have hdisj : Disjoint (I ∩ H) (I \ H) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx').2 (mem_inter.mp hx).2
  have hunion : (I ∩ H) ∪ (I \ H) = I := by
    ext x
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  have htotEq : (∑ p ∈ K, bareContacts G I p) =
      (∑ p ∈ K, bareContacts G (I ∩ H) p) +
        (∑ p ∈ K, bareContacts G (I \ H) p) := by
    have hpoint : ∀ p, bareContacts G I p =
        bareContacts G (I ∩ H) p + bareContacts G (I \ H) p := by
      intro p
      rw [← bareContacts_union_disjoint (G := G) hdisj p, hunion]
    rw [sum_congr rfl (fun p _ => hpoint p), sum_add_distrib]
  have hhighEq : (∑ p ∈ K, bareContacts G (I ∩ H) p) =
      ∑ v ∈ I ∩ H, bareContacts G K v := sum_bareContacts_comm K (I ∩ H)
  have hKv (v : Fin 67) (hv : v ∈ I ∩ H) : bareContacts G K v = bareContacts G H v := by
    have hdisj2 : Disjoint (I ∩ H) K := by
      apply Finset.disjoint_left.mpr
      intro x hx hxk
      exact (mem_sdiff.mp hxk).2 (mem_inter.mp hx).1
    have hunion2 : (I ∩ H) ∪ K = H := by
      ext x
      simp only [K, mem_union, mem_inter, mem_sdiff]
      tauto
    have hsplit := bareContacts_union_disjoint (G := G) hdisj2 v
    rw [hunion2] at hsplit
    have hzero : bareContacts G (I ∩ H) v = 0 := by
      apply card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxIH, hxv⟩ := mem_filter.mp hx
      exact hI (mem_inter.mp hv).1 (mem_inter.mp hxIH).1 hxv.1.ne hxv.1
    omega
  have hPsum2 : (∑ v ∈ I ∩ P, bareContacts G H v) = 10 := by
    have hEach : ∀ v ∈ I ∩ P, bareContacts G H v = 2 :=
      fun v hv => P_high_contacts_eq_two (mem_inter.mp hv).2
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hi5']
  have hhigh : (∑ p ∈ K, bareContacts G (I ∩ H) p) =
      10 + (bareDegree G w - spokes G H w) := by
    rw [hhighEq, sum_congr rfl hKv, hdec, sum_union hIHdisj, sum_singleton, hPsum2]
    have hsplitw := bareContacts_partition (G := G) (I := univ) (H := H) w
    have hsp : bareContacts G (univ \ H) w = spokes G H w := rfl
    have hhi : bareContacts G (univ ∩ H) w = bareContacts G H w := by rw [univ_inter]
    have hdeg : bareContacts G univ w = bareDegree G w := rfl
    have hcut := (bare_row_cut (G := G) (H := H) w).1
    have hcut2 := (bare_row_cut (G := G) (H := H) w).2
    rw [hcut2] at hcut
    omega
  have hlowpart : ((exclusiveLowSet G H P) ∩ I).card ≤
      ∑ p ∈ K, bareContacts G (I \ H) p := by
    have hsub : (exclusiveLowSet G H P) ∩ I ⊆ I \ H := by
      intro x hx
      obtain ⟨hxExc, hxI⟩ := mem_inter.mp hx
      exact mem_sdiff.mpr ⟨hxI, (mem_sdiff.mp (exclusiveLowSet_subset_lows hxExc)).2⟩
    have h1 : ((exclusiveLowSet G H P) ∩ I).card ≤
        ∑ x ∈ (exclusiveLowSet G H P) ∩ I, bareContacts G K x := by
      have hEach : ∀ x ∈ (exclusiveLowSet G H P) ∩ I, 1 ≤ bareContacts G K x := by
        intro x hx
        obtain ⟨hxExc, hxI⟩ := mem_inter.mp hx
        obtain ⟨hxNotH, p, hpP, hpx, huniq⟩ := mem_exclusiveLowSet.mp hxExc
        have hpNotI : p ∉ I := by
          intro hpI
          exact hI hpI hxI hpx.1.ne hpx.1
        have hpK : p ∈ K := mem_sdiff.mpr ⟨hPsubH hpP, hpNotI⟩
        exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hpK, bare_symm_support hpx⟩⟩
      have := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, mul_one] at this
      exact this
    exact (h1.trans (sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G K x) hsub
      (fun _ _ _ => Nat.zero_le _))).trans
      (le_of_eq (sum_bareContacts_comm (I \ H) K))
  have htotlower : 10 + (bareDegree G w - spokes G H w) +
      ((exclusiveLowSet G H P) ∩ I).card ≤ ∑ p ∈ K, bareContacts G I p := by
    rw [htotEq, hhigh]
    exact Nat.add_le_add_left hlowpart _
  exact htotlower.trans hupper

open Classical in
/-- With `R` the selected exclusive low count is at most one. -/
theorem P_seven_i_five_e_le_one_of_R
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi5 : (I ∩ eightTenHighs G H).card = 5)
    (hw6 : (I ∩ H).card = 6)
    {w : Fin 67} (hwW : w ∈ (I ∩ H) \ eightTenHighs G H)
    (hdec : I ∩ H = (I ∩ eightTenHighs G H) ∪ {w})
    (hR : IsRHigh G H w) :
    ((exclusiveLowSet G H (eightTenHighs G H)) ∩ I).card ≤ 1 := by
  obtain ⟨hb, hc⟩ := hR
  have hE := P_seven_i_five_excess_zero_of_bare_ten hNo14 hLow hI hI13 hi5 hw6 hwW hdec hb
  have hraw := P_seven_i_five_exclusive_selected_le hG hNo14 hH hLow hSpokes hAlpha
    hI hI13 hi5 hw6 hwW hdec
  omega

open Classical in
/-- With `T0` no selected low is exclusive. -/
theorem P_seven_i_five_e_zero_of_T0
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi5 : (I ∩ eightTenHighs G H).card = 5)
    (hw6 : (I ∩ H).card = 6)
    {w : Fin 67} (hwW : w ∈ (I ∩ H) \ eightTenHighs G H)
    (hdec : I ∩ H = (I ∩ eightTenHighs G H) ∪ {w})
    (hT0 : IsT0High G H w) :
    ((exclusiveLowSet G H (eightTenHighs G H)) ∩ I).card = 0 := by
  obtain ⟨hb, hc⟩ := hT0
  have hE := P_seven_i_five_excess_zero_of_bare_ten hNo14 hLow hI hI13 hi5 hw6 hwW hdec hb
  have hraw := P_seven_i_five_exclusive_selected_le hG hNo14 hH hLow hSpokes hAlpha
    hI hI13 hi5 hw6 hwW hdec
  omega

open Classical in
/-- With `T1` no selected low is exclusive. -/
theorem P_seven_i_five_e_zero_of_T1
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi5 : (I ∩ eightTenHighs G H).card = 5)
    (hw6 : (I ∩ H).card = 6)
    {w : Fin 67} (hwW : w ∈ (I ∩ H) \ eightTenHighs G H)
    (hdec : I ∩ H = (I ∩ eightTenHighs G H) ∪ {w})
    (hT1 : IsT1High G H w) :
    ((exclusiveLowSet G H (eightTenHighs G H)) ∩ I).card = 0 := by
  obtain ⟨hb, hc⟩ := hT1
  have hE := P_seven_i_five_excess_le_one_of_bare_eleven hNo14 hLow hI hI13 hi5 hw6 hwW hdec hb
  have hraw := P_seven_i_five_exclusive_selected_le hG hNo14 hH hLow hSpokes hAlpha
    hI hI13 hi5 hw6 hwW hdec
  omega

#print axioms P_seven_i_five_outside
#print axioms P_seven_i_five_profile
#print axioms P_seven_i_five_excess_le
#print axioms P_seven_i_five_excess_zero_of_bare_ten
#print axioms P_seven_i_five_excess_le_one_of_bare_eleven
#print axioms P_seven_i_five_exclusive_selected_le
#print axioms P_seven_i_five_e_le_one_of_R
#print axioms P_seven_i_five_e_zero_of_T0
#print axioms P_seven_i_five_e_zero_of_T1

/-! ## The exterior pair at an isolated hub -/

open Classical in
/-- Every `u ∈ P` isolated in `G[P]` has both high bare neighbours outside `P`. -/
theorem isolated_high_neighbours_outside
    {u : Fin 67} (huP : u ∈ eightTenHighs G H)
    (hIso : ∀ v ∈ eightTenHighs G H, ¬ Bare G u v) :
    H.filter (Bare G u) ⊆ (H \ eightTenHighs G H) := by
  classical
  intro v hv
  obtain ⟨hvH, huv⟩ := mem_filter.mp hv
  exact mem_sdiff.mpr ⟨hvH, fun hvP => hIso v hvP huv⟩

open Classical in
/-- The selected non-`P` highs of a terminal at an isolated hub are exactly its
two high bare neighbours. -/
theorem isolated_terminal_exterior
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H)
    (hIso : ∀ v ∈ eightTenHighs G H, ¬ Bare G u v)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu) :
    ((Iu ∩ H) \ eightTenHighs G H) = H.filter (Bare G u) ∧
      (((Iu ∩ H) \ eightTenHighs G H).card = 2) ∧
      (Iu ∩ eightTenHighs G H).card = 4 := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hold := T.oldHighs
  change H.filter (Bare G u) ⊆ Iu ∩ H at hold
  have hNsub : H.filter (Bare G u) ⊆ (Iu ∩ H) \ P := by
    intro v hv
    have hvIH := hold hv
    exact mem_sdiff.mpr ⟨hvIH, fun hvP => hIso v hvP (mem_filter.mp hv).2⟩
  have hNcard : (H.filter (Bare G u)).card = 2 := by
    change bareContacts G H u = 2
    exact P_high_contacts_eq_two huP
  have hwidth : (Iu ∩ H).card = 6 := T.width
  have hP4ge : 4 ≤ (Iu ∩ eightTenHighs G H).card :=
    eight_ten_terminal_selects_four_P hG hNo14 hH hLow hSpokes hAlpha hQ T
  have hP4ge' : 4 ≤ (Iu ∩ P).card := by simpa [P] using hP4ge
  have hun : ((Iu ∩ H) \ P) ∪ (Iu ∩ P) = Iu ∩ H := by
    ext x
    simp only [mem_union, mem_sdiff, mem_inter]
    tauto
  have hdis : Disjoint ((Iu ∩ H) \ P) (Iu ∩ P) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx).2 (mem_inter.mp hx').2
  have hcard := card_union_of_disjoint hdis
  rw [hun, hwidth] at hcard
  have hcard2 : ((Iu ∩ H) \ P).card + (Iu ∩ P).card = 6 := by
    simpa using hcard.symm
  have hPgeP : 4 ≤ (Iu ∩ P).card := hP4ge'
  have hXgeP : 2 ≤ ((Iu ∩ H) \ P).card :=
    le_trans (le_of_eq hNcard.symm) (card_le_card hNsub)
  have hX2P : ((Iu ∩ H) \ P).card = 2 := by omega
  have hP4P : (Iu ∩ P).card = 4 := by omega
  have hXN : H.filter (Bare G u) = (Iu ∩ H) \ P :=
    eq_of_subset_of_card_le hNsub (by omega)
  exact ⟨by simpa [P] using hXN.symm, by simpa [P] using hX2P,
    by simpa [P] using hP4P⟩

/-! ### The two exterior types -/

/-- A finite arithmetic classification of the exterior pair. -/
private theorem exterior_pair_arith
    {cx cy bxx byy : ℕ}
    (hc : 14 ≤ cx + cy) (hb : 20 ≤ bxx + byy)
    (hxenv : bxx + cx ≤ 18) (hyenv : byy + cy ≤ 18)
    (hcx8 : cx ≤ 8) (hcy8 : cy ≤ 8)
    (hxP : ¬ (cx = 8 ∧ bxx = 10)) (hyP : ¬ (cy = 8 ∧ byy = 10))
    (hxQ : ¬ (cx = 7 ∧ bxx = 11)) (hyQ : ¬ (cy = 7 ∧ byy = 11))
    (hx12 : bxx ≠ 12) (hy12 : byy ≠ 12) :
    (cx = 7 ∧ bxx = 10 ∧ cy = 7 ∧ byy = 10) ∨
      (cx = 6 ∧ bxx = 11 ∧ cy = 8 ∧ byy = 9) ∨
      (cx = 8 ∧ bxx = 9 ∧ cy = 6 ∧ byy = 11) := by
  have hcx6 : 6 ≤ cx := by omega
  have hcy6 : 6 ≤ cy := by omega
  interval_cases cx <;> interval_cases cy <;> omega

open Classical in
/-- The pair of exterior highs at an isolated hub is `R,R` or `T1,Z`. -/
theorem isolated_terminal_pair_profile
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H)
    (hIso : ∀ v ∈ eightTenHighs G H, ¬ Bare G u v)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu) :
    ((∃ x y : Fin 67,
      ((Iu ∩ H) \ eightTenHighs G H) = {x, y} ∧ x ≠ y ∧
        ((IsRHigh G H x ∧ IsRHigh G H y) ∨
         (IsT1High G H x ∧ IsZHigh G H y) ∨
         (IsZHigh G H x ∧ IsT1High G H y))) ∧
      (spokeDeficit G H Iu = 2)) := by
  classical
  let P := eightTenHighs G H
  let X := (Iu ∩ H) \ P
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  obtain ⟨hXeq, hX2, hP4⟩ :=
    isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T
  have hXsubH : X ⊆ H := fun v hv => (mem_inter.mp (mem_sdiff.mp hv).1).2
  -- the two exterior highs
  obtain ⟨x, y, hxy, hXpair⟩ := Finset.card_eq_two.mp hX2
  have hxX : x ∈ X := by
    change x ∈ (Iu ∩ H) \ eightTenHighs G H
    rw [hXpair]; simp
  have hyX : y ∈ X := by
    change y ∈ (Iu ∩ H) \ eightTenHighs G H
    rw [hXpair]; simp
  have hxH : x ∈ H := hXsubH hxX
  have hyH : y ∈ H := hXsubH hyX
  have hxNotP : x ∉ P := (mem_sdiff.mp hxX).2
  have hyNotP : y ∉ P := (mem_sdiff.mp hyX).2
  -- decomposition of the selected highs
  have hIHdec : Iu ∩ H = (Iu ∩ P) ∪ X := by
    ext z
    simp only [X, mem_union, mem_inter, mem_sdiff]
    tauto
  have hdisj : Disjoint (Iu ∩ P) X := by
    apply Finset.disjoint_left.mpr
    intro z hz hzX
    exact (mem_sdiff.mp hzX).2 (mem_inter.mp hz).2
  have hXpair' : X = ({x, y} : Finset (Fin 67)) := by
    simpa [X, P] using hXpair
  have hIHpair : Iu ∩ H = (Iu ∩ P) ∪ {x, y} := by rw [hIHdec, hXpair']
  have hxynotmem : x ∉ (Iu ∩ P) := fun h => (mem_sdiff.mp hxX).2 (mem_inter.mp h).2
  have hynotmem : y ∉ (Iu ∩ P) := fun h => (mem_sdiff.mp hyX).2 (mem_inter.mp h).2
  have hsumB : (∑ v ∈ Iu ∩ H, bareDegree G v) =
      (∑ v ∈ Iu ∩ P, bareDegree G v) + bareDegree G x + bareDegree G y := by
    rw [hIHdec, Finset.sum_union hdisj, hXpair']
    rw [Finset.sum_pair hxy]
    ring
  have hsumC : (∑ v ∈ Iu ∩ H, spokes G H v) =
      (∑ v ∈ Iu ∩ P, spokes G H v) + spokes G H x + spokes G H y := by
    rw [hIHdec, Finset.sum_union hdisj, hXpair']
    rw [Finset.sum_pair hxy]
    ring
  have hPbsum : (∑ v ∈ Iu ∩ P, bareDegree G v) = 40 := by
    have hEach : ∀ v ∈ Iu ∩ P, bareDegree G v = 10 := by
      intro v hv
      exact (mem_filter.mp (mem_inter.mp hv).2).2.2
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hP4]
  have hPssum : (∑ v ∈ Iu ∩ P, spokes G H v) = 32 := by
    have hEach : ∀ v ∈ Iu ∩ P, spokes G H v = 8 := by
      intro v hv
      exact (mem_filter.mp (mem_inter.mp hv).2).2.1
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hP4]
  have hbxy : 20 ≤ bareDegree G x + bareDegree G y := by
    have := T.highSum
    rw [hsumB, hPbsum] at this
    omega
  -- the spoke deficit is at most two
  have hDefLe : spokeDeficit G H Iu ≤ 2 := by
    have hbud := T.budget
    omega
  have hDefEq : spokeDeficit G H Iu =
      (8 - spokes G H x) + (8 - spokes G H y) := by
    unfold spokeDeficit
    rw [Finset.sum_tsub_distrib (s := Iu ∩ H) (f := fun _ => 8)
      (g := fun v => spokes G H v)]
    · rw [sum_const, smul_eq_mul, hsumC, hPssum, T.width]
      have hx8 := hSpokes x hxH
      have hy8 := hSpokes y hyH
      omega
    · intro v hv
      exact hSpokes v (mem_inter.mp hv).2
  have hcxy : 14 ≤ spokes G H x + spokes G H y := by
    rw [hDefEq] at hDefLe
    have hx8 := hSpokes x hxH
    have hy8 := hSpokes y hyH
    omega
  have hxenv : bareDegree G x + spokes G H x ≤ 18 := by
    let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
    exact c.grade_add_spokes_le_eighteen hAlpha.le hxH
  have hyenv : bareDegree G y + spokes G H y ≤ 18 := by
    let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
    exact c.grade_add_spokes_le_eighteen hAlpha.le hyH
  have hx8 : spokes G H x ≤ 8 := hSpokes x hxH
  have hy8 : spokes G H y ≤ 8 := hSpokes y hyH
  have hxP : ¬ (spokes G H x = 8 ∧ bareDegree G x = 10) := by
    rintro ⟨h8, h10⟩
    exact hxNotP (mem_filter.mpr ⟨hxH, h8, h10⟩)
  have hyP : ¬ (spokes G H y = 8 ∧ bareDegree G y = 10) := by
    rintro ⟨h8, h10⟩
    exact hyNotP (mem_filter.mpr ⟨hyH, h8, h10⟩)
  have hxQ : ¬ (spokes G H x = 7 ∧ bareDegree G x = 11) := by
    rintro ⟨h7, h11⟩
    have hxQmem : x ∈ sevenElevenHighs G H := by
      rw [show sevenElevenHighs G H =
        H.filter (fun v => spokes G H v = 7 ∧ bareDegree G v = 11) from rfl]
      exact mem_filter.mpr ⟨hxH, h7, h11⟩
    rw [hQ] at hxQmem
    simp at hxQmem
  have hyQ : ¬ (spokes G H y = 7 ∧ bareDegree G y = 11) := by
    rintro ⟨h7, h11⟩
    have hyQmem : y ∈ sevenElevenHighs G H := by
      rw [show sevenElevenHighs G H =
        H.filter (fun v => spokes G H v = 7 ∧ bareDegree G v = 11) from rfl]
      exact mem_filter.mpr ⟨hyH, h7, h11⟩
    rw [hQ] at hyQmem
    simp at hyQmem
  have hx12 : bareDegree G x ≠ 12 := by
    intro h12
    have hc5 := thirteen_thirteen_grade_twelve_spokes_le_five hG hNo14 hH hLow hSpokes
      hAlpha.le hxH h12
    omega
  have hy12 : bareDegree G y ≠ 12 := by
    intro h12
    have hc5 := thirteen_thirteen_grade_twelve_spokes_le_five hG hNo14 hH hLow hSpokes
      hAlpha.le hyH h12
    omega
  have harith := exterior_pair_arith hcxy hbxy hxenv hyenv hx8 hy8 hxP hyP hxQ hyQ hx12 hy12
  have hDef2 : spokeDeficit G H Iu = 2 := by
    rcases harith with ⟨hc7, hbx, hcy7, hby⟩ | harith'
    · rw [hDefEq, hc7, hcy7]
    · rcases harith' with ⟨hc6, hb11, hc8, hb9⟩ | ⟨hc8, hb9, hc6, hb11⟩
      · rw [hDefEq, hc6, hc8]
      · rw [hDefEq, hc8, hc6]
  refine ⟨⟨x, y, hXpair, hxy, ?_⟩, hDef2⟩
  rcases harith with ⟨hc7, hbx, hcy7, hby⟩ | harith'
  · exact Or.inl ⟨⟨hbx, hc7⟩, ⟨hby, hcy7⟩⟩
  · rcases harith' with ⟨hc6, hb11, hc8, hb9⟩ | ⟨hc8, hb9, hc6, hb11⟩
    · exact Or.inr (Or.inl ⟨⟨hb11, hc6⟩, ⟨hb9, hc8⟩⟩)
    · exact Or.inr (Or.inr ⟨⟨hb9, hc8⟩, ⟨hb11, hc6⟩⟩)

/-! ### Exact contacts at the other omitted highs -/

open Classical in
/-- The high bare contact count is the bare degree minus the low spokes. -/
theorem bareContacts_H_eq_degree_sub_spokes (v : Fin 67) :
    bareContacts G H v = bareDegree G v - spokes G H v := by
  have h := (bare_row_cut (G := G) (H := H) v).1
  have h2 := (bare_row_cut (G := G) (H := H) v).2
  rw [h2] at h
  omega

open Classical in
/-- At an isolated hub, the terminal has no marked shortage and no remaining
excess. -/
theorem isolated_terminal_shortage_zero
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H)
    (hIso : ∀ v ∈ eightTenHighs G H, ¬ Bare G u v)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu) :
    markedShortage G H Iu u = 0 ∧ bareRemainingExcess G H Iu u = 0 := by
  have hpair := isolated_terminal_pair_profile hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T
  have hDef : spokeDeficit G H Iu = 2 := hpair.2
  have hbud := T.budget
  omega

open Classical in
/-- At an isolated hub, every omitted high other than the hub receives exactly
two bare high contacts from the six selected highs. -/
theorem isolated_terminal_other_contacts_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H)
    (hIso : ∀ v ∈ eightTenHighs G H, ¬ Bare G u v)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu) :
    ∀ j ∈ (H \ Iu).erase u, bareContacts G (Iu ∩ H) j = 2 := by
  classical
  let P := eightTenHighs G H
  let X := (Iu ∩ H) \ P
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  obtain ⟨hXeq, hX2, hP4⟩ :=
    isolated_terminal_exterior hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T
  obtain ⟨⟨x, y, hXpair, hxy, htypes⟩, hDef2⟩ :=
    isolated_terminal_pair_profile hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T
  have hshort := (isolated_terminal_shortage_zero hG hNo14 hH hLow hSpokes hAlpha hQ
    huP hIso T).1
  have hXsubIH : X ⊆ Iu ∩ H := fun v hv => (mem_sdiff.mp hv).1
  have hxX : x ∈ X := by
    change x ∈ (Iu ∩ H) \ eightTenHighs G H
    rw [hXpair]; simp
  have hyX : y ∈ X := by
    change y ∈ (Iu ∩ H) \ eightTenHighs G H
    rw [hXpair]; simp
  have hxH : x ∈ H := (mem_inter.mp (hXsubIH hxX)).2
  have hyH : y ∈ H := (mem_inter.mp (hXsubIH hyX)).2
  have hXpair' : X = ({x, y} : Finset (Fin 67)) := by
    simpa [X, P] using hXpair
  -- the two selected exterior highs are exactly the high neighbours of `u`
  have hfilterX : (Iu ∩ H).filter (Bare G u) = X := by
    apply Finset.Subset.antisymm
    · intro v hv
      obtain ⟨hvIH, hvB⟩ := mem_filter.mp hv
      have hvH : v ∈ H := (mem_inter.mp hvIH).2
      have hvN : v ∈ H.filter (Bare G u) := mem_filter.mpr ⟨hvH, hvB⟩
      rw [← hXeq] at hvN
      exact hvN
    · intro v hv
      have hvB : Bare G u v := by
        have hvN : v ∈ H.filter (Bare G u) := by rw [← hXeq]; exact hv
        exact (mem_filter.mp hvN).2
      exact mem_filter.mpr ⟨hXsubIH hv, hvB⟩
  have huNotI : u ∉ Iu := eightTen_hub_not_mem T
  have hcontactU : bareContacts G (Iu ∩ H) u = 2 := by
    rw [show bareContacts G (Iu ∩ H) u = ((Iu ∩ H).filter (Bare G u)).card from rfl,
      hfilterX, hX2]
  -- total selected-high contacts to all omitted highs
  have hsumH : (∑ j ∈ H \ Iu, bareContacts G (Iu ∩ H) j) =
      ∑ v ∈ Iu ∩ H, bareContacts G (H \ Iu) v :=
    sum_bareContacts_comm (H \ Iu) (Iu ∩ H)
  have hpoint : ∀ v ∈ Iu ∩ H,
      bareContacts G (H \ Iu) v = bareContacts G H v := by
    intro v hv
    have hdisj : Disjoint (Iu ∩ H) (H \ Iu) := by
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      exact (mem_sdiff.mp hz').2 (mem_inter.mp hz).1
    have hunion : (Iu ∩ H) ∪ (H \ Iu) = H := by
      ext z
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    have hsplit := bareContacts_union_disjoint (G := G) hdisj v
    rw [hunion] at hsplit
    have hzero : bareContacts G (Iu ∩ H) v = 0 := by
      apply card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro z hz
      obtain ⟨hzIH, hzv⟩ := mem_filter.mp hz
      exact T.independent (mem_inter.mp hv).1 (mem_inter.mp hzIH).1 hzv.1.ne hzv.1
    omega
  have hIHdec : Iu ∩ H = (Iu ∩ P) ∪ X := by
    ext z
    simp only [X, mem_union, mem_inter, mem_sdiff]
    tauto
  have hdisjPX : Disjoint (Iu ∩ P) X := by
    apply Finset.disjoint_left.mpr
    intro z hz hzX
    exact (mem_sdiff.mp hzX).2 (mem_inter.mp hz).2
  have hPpart : (∑ v ∈ Iu ∩ P, bareContacts G H v) = 8 := by
    have hEach : ∀ v ∈ Iu ∩ P, bareContacts G H v = 2 :=
      fun v hv => P_high_contacts_eq_two (mem_inter.mp hv).2
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hP4]
  have hXpart : (∑ v ∈ X, bareContacts G H v) = 6 := by
    rw [hXpair', Finset.sum_pair hxy]
    have hxbc := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) x
    have hybc := bareContacts_H_eq_degree_sub_spokes (G := G) (H := H) y
    rcases htypes with ⟨hRx, hRy⟩ | ⟨hT1x, hZy⟩ | ⟨hZx, hT1y⟩
    · obtain ⟨hbx, hcx⟩ := hRx; obtain ⟨hby, hcy⟩ := hRy
      rw [hxbc, hybc, hbx, hcx, hby, hcy]
    · obtain ⟨hbx, hcx⟩ := hT1x; obtain ⟨hby, hcy⟩ := hZy
      rw [hxbc, hybc, hbx, hcx, hby, hcy]
    · obtain ⟨hbx, hcx⟩ := hZx; obtain ⟨hby, hcy⟩ := hT1y
      rw [hxbc, hybc, hbx, hcx, hby, hcy]
  have hsumTotal : (∑ j ∈ H \ Iu, bareContacts G (Iu ∩ H) j) = 14 := by
    rw [hsumH, sum_congr rfl hpoint, hIHdec, sum_union hdisjPX, hPpart, hXpart]
  have huHout : u ∈ H \ Iu := mem_sdiff.mpr ⟨hPsubH huP, huNotI⟩
  have hsumErase : (∑ j ∈ (H \ Iu).erase u, bareContacts G (Iu ∩ H) j) = 12 := by
    have hsplit := Finset.sum_erase_add (s := H \ Iu)
      (f := fun j => bareContacts G (Iu ∩ H) j) huHout
    rw [hsumTotal, hcontactU] at hsplit
    omega
  -- each of the six remaining omitted highs has at least two contacts
  have hge : ∀ j ∈ (H \ Iu).erase u, 2 ≤ bareContacts G (Iu ∩ H) j := by
    intro j hj
    have hterm : 2 - bareContacts G (Iu ∩ H) j = 0 := by
      have hle := Finset.single_le_sum
        (f := fun j => 2 - bareContacts G (Iu ∩ H) j)
        (fun _ _ => Nat.zero_le _) hj
      change 2 - bareContacts G (Iu ∩ H) j ≤ markedShortage G H Iu u at hle
      omega
    omega
  have hcardErase : ((H \ Iu).erase u).card = 6 := by
    have hHpart := card_sdiff_add_card_inter H Iu
    have hinter : H ∩ Iu = Iu ∩ H := inter_comm H Iu
    rw [hinter, T.width, hH] at hHpart
    have hcard7 : (H \ Iu).card = 7 := by omega
    rw [card_erase_of_mem huHout, hcard7]
  intro j hj
  have hlower : 2 * ((H \ Iu).erase u).card ≤
      ∑ i ∈ (H \ Iu).erase u, bareContacts G (Iu ∩ H) i := by
    have hsum := sum_le_sum (s := (H \ Iu).erase u) hge
    rw [sum_const, smul_eq_mul, Nat.mul_comm] at hsum
    exact hsum
  rw [hcardErase, hsumErase] at hlower
  have hgej : 2 ≤ bareContacts G (Iu ∩ H) j := hge j hj
  by_contra hne
  have h3 : 3 ≤ bareContacts G (Iu ∩ H) j := by omega
  have hsplit := Finset.sum_erase_add (s := (H \ Iu).erase u)
    (f := fun i => bareContacts G (Iu ∩ H) i) hj
  have hrest : 2 * (((H \ Iu).erase u).erase j).card ≤
      ∑ i ∈ ((H \ Iu).erase u).erase j, bareContacts G (Iu ∩ H) i := by
    have hsum := sum_le_sum (s := ((H \ Iu).erase u).erase j)
      (fun i hi => hge i (mem_of_mem_erase hi))
    rw [sum_const, smul_eq_mul, Nat.mul_comm] at hsum
    exact hsum
  have hrestCard : (((H \ Iu).erase u).erase j).card = 5 := by
    rw [card_erase_of_mem hj, hcardErase]
  rw [hrestCard] at hrest
  rw [hsumErase] at hsplit
  omega

open Classical in
/-- An omitted `P`-vertex must have all of its `P`-neighbours selected: the
terminal gives it two selected high contacts, and it has only
`2 - deg_P(q)` high neighbours outside `P`. -/
theorem isolated_terminal_P_neighbours_selected
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} (huP : u ∈ eightTenHighs G H)
    (hIso : ∀ v ∈ eightTenHighs G H, ¬ Bare G u v)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    {q : Fin 67} (hqP : q ∈ eightTenHighs G H) (hqNotI : q ∉ Iu) (hqNeU : q ≠ u) :
    bareContacts G (eightTenHighs G H) q ≤
      bareContacts G (Iu ∩ eightTenHighs G H) q := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hqH : q ∈ H := hPsubH hqP
  have hdle2 : bareContacts G P q ≤ 2 := by
    have hle : bareContacts G P q ≤ bareContacts G H q := by
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨hPsubH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have h2 := P_high_contacts_eq_two (G := G) (H := H) hqP
    omega
  have hqerase : q ∈ (H \ Iu).erase u :=
    mem_erase.mpr ⟨hqNeU, mem_sdiff.mpr ⟨hqH, hqNotI⟩⟩
  have hcontact2 := isolated_terminal_other_contacts_two
    hG hNo14 hH hLow hSpokes hAlpha hQ huP hIso T q hqerase
  have hsub : (Iu ∩ H).filter (Bare G q) ⊆
      ((Iu ∩ P) ∪ (H \ P)).filter (Bare G q) := by
    intro x hx
    obtain ⟨hxIH, hxB⟩ := mem_filter.mp hx
    have hxH : x ∈ H := (mem_inter.mp hxIH).2
    by_cases hxP : x ∈ P
    · exact mem_filter.mpr ⟨mem_union_left _
        (mem_inter.mpr ⟨(mem_inter.mp hxIH).1, hxP⟩), hxB⟩
    · exact mem_filter.mpr ⟨mem_union_right _
        (mem_sdiff.mpr ⟨hxH, hxP⟩), hxB⟩
  have hupper1 : bareContacts G (Iu ∩ H) q ≤
      bareContacts G ((Iu ∩ P) ∪ (H \ P)) q := by
    change ((Iu ∩ H).filter (Bare G q)).card ≤
      (((Iu ∩ P) ∪ (H \ P)).filter (Bare G q)).card
    exact card_le_card hsub
  have hdisj : Disjoint (Iu ∩ P) (H \ P) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    exact (mem_sdiff.mp hx').2 (mem_inter.mp hx).2
  have husplit : bareContacts G ((Iu ∩ P) ∪ (H \ P)) q =
      bareContacts G (Iu ∩ P) q + bareContacts G (H \ P) q :=
    bareContacts_union_disjoint (G := G) hdisj q
  have hout : bareContacts G (H \ P) q = 2 - bareContacts G P q :=
    P_out_eq_two_sub (G := G) (H := H) (u := q) hqP
  have hselLe : bareContacts G (Iu ∩ P) q ≤ bareContacts G P q := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2, (mem_filter.mp hx).2⟩
  have hupper : bareContacts G (Iu ∩ H) q ≤
      bareContacts G (Iu ∩ P) q + (2 - bareContacts G P q) := by
    calc bareContacts G (Iu ∩ H) q
        ≤ bareContacts G ((Iu ∩ P) ∪ (H \ P)) q := hupper1
      _ = bareContacts G (Iu ∩ P) q + bareContacts G (H \ P) q := husplit
      _ = bareContacts G (Iu ∩ P) q + (2 - bareContacts G P q) := by rw [hout]
  change bareContacts G P q ≤ bareContacts G (Iu ∩ P) q
  omega

open Classical in
/-- If a terminal at an isolated hub `u` selects another isolated hub `v`, then
the two exterior pairs are disjoint. -/
theorem isolated_exterior_pairs_disjoint
    {u v : Fin 67} (huP : u ∈ eightTenHighs G H)
    (hIsoU : ∀ w ∈ eightTenHighs G H, ¬ Bare G u w)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu)
    (hvIu : v ∈ Iu) :
    Disjoint (H.filter (Bare G u)) (H.filter (Bare G v)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro w hwu hwv
  have hwIH := T.oldHighs hwu
  have hwI : w ∈ Iu := (mem_inter.mp hwIH).1
  have hwBv : Bare G v w := (mem_filter.mp hwv).2
  exact T.independent hwI hvIu hwBv.1.ne' hwBv.1.symm

#print axioms isolated_high_neighbours_outside
#print axioms isolated_terminal_exterior
#print axioms exterior_pair_arith
#print axioms isolated_terminal_pair_profile
#print axioms isolated_terminal_shortage_zero
#print axioms isolated_terminal_other_contacts_two
#print axioms isolated_terminal_P_neighbours_selected
#print axioms isolated_exterior_pairs_disjoint

end Erdos151.Order67.ThirteenHighThirteen
