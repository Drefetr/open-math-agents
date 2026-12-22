import Order67ThirteenHighThirteenPEightExcess

/-!
# Excluding five selected `(10,8)` highs

At `|P| = 8` a maximum set that selects five members of `P` has one further
non-`P` high `w`.  The high bare sum forces `b_w ≥ 10` and the deficit cap
forces `c_w ≥ 6`, leaving `(10,6)`, `(10,7)` or `(11,6)`.

The seven omitted highs absorb at most `14 + E` contacts while the selected
highs already send `10 + (b_w − c_w) + e` of them, so `e ≤ 4 + E − b_w + c_w`.
Together with `E ≤ b_w − 10` this makes `94 − d + 2e + E ≤ 49`, contradicting
`F + F₀ ≥ 52`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private theorem bare_symm_five {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
/-- A `P` high has bare high contact count `2`. -/
theorem P_contacts_high_two {u : Fin 67} (hu : u ∈ eightTenHighs G H) :
    bareContacts G H u = 2 := P_high_contacts_eq_two hu

open Classical in
/-- The `i = 5` branch is impossible at eight members of `P`. -/
theorem P_eight_not_select_five
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp8 : (eightTenHighs G H).card = 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi5 : (I ∩ eightTenHighs G H).card = 5) : False := by
  classical
  let P := eightTenHighs G H
  let W := (I ∩ H) \ P
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hi5' : (I ∩ P).card = 5 := hi5
  have hw6 : (I ∩ H).card = 6 := P_eight_width_six hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI hI13
  have hW1 : W.card = 1 := by
    have hi5' : (I ∩ P).card = 5 := hi5
    have hPeq : (I ∩ H) \ P = (I ∩ H) \ (I ∩ P) := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    have hsub : I ∩ P ⊆ I ∩ H := inter_subset_inter_left hPsubH
    rw [show W = (I ∩ H) \ P from rfl, hPeq, card_sdiff_of_subset hsub]
    omega
  obtain ⟨w, hWw⟩ := Finset.card_eq_one.mp hW1
  have hwW : w ∈ W := by rw [hWw]; simp
  have hwIH : w ∈ I ∩ H := (mem_sdiff.mp hwW).1
  have hwNotP : w ∉ P := (mem_sdiff.mp hwW).2
  have hwI : w ∈ I := (mem_inter.mp hwIH).1
  have hwH : w ∈ H := (mem_inter.mp hwIH).2
  -- decomposition of the selected highs
  have hIHdec : I ∩ H = (I ∩ P) ∪ {w} := by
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
      · exact mem_inter.mpr ⟨(mem_inter.mp hx).1, hPsubH (mem_inter.mp hx).2⟩
      · rw [mem_singleton.mp hx]; exact hwIH
  have hIHdisj : Disjoint (I ∩ P) {w} := by
    apply Finset.disjoint_left.mpr
    intro x hx hxw
    exact hwNotP (mem_singleton.mp hxw ▸ (mem_inter.mp hx).2)
  -- high sum lower bound
  have hbge : 10 ≤ bareDegree G w := by
    have hsum := high_sum_ge_sixty hG hNo14 hLow hI hI13 hw6
    rw [hIHdec, sum_union hIHdisj, sum_singleton] at hsum
    have hPsum : (∑ v ∈ I ∩ P, bareDegree G v) = 50 := by
      have hEach : ∀ v ∈ I ∩ P, bareDegree G v = 10 := by
        intro v hv
        exact (mem_filter.mp (mem_inter.mp hv).2).2.2
      rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hi5]
    rw [hPsum] at hsum
    omega
  -- deficit lower bound on the spoke count
  have hcge : 6 ≤ spokes G H w := by
    have hdef := thirteen_thirteen_spoke_deficit_le hG hNo14 hH hAlpha hLow hSpokes hI hI13
    change (∑ v ∈ I ∩ H, (8 - spokes G H v)) ≤ (I ∩ H).card - 4 at hdef
    rw [hIHdec, sum_union hIHdisj, sum_singleton] at hdef
    have hPzero : (∑ v ∈ I ∩ P, (8 - spokes G H v)) = 0 := by
      have hEach : ∀ v ∈ I ∩ P, (8 - spokes G H v) = 0 := by
        intro v hv
        have := (mem_filter.mp (mem_inter.mp hv).2).2.1
        omega
      rw [sum_congr rfl hEach]
      simp
    rw [hPzero, ← hIHdec, hw6] at hdef
    omega
  have hbc : bareDegree G w + spokes G H w ≤ 18 := by
    let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
    exact c.grade_add_spokes_le_eighteen hAlpha.le hwH
  have hb13 : bareDegree G w ≤ 13 :=
    (bare_degree_le_independence_number G w).trans hAlpha.le
  -- classification of the non-`P` high
  have hprofile : (bareDegree G w = 10 ∧ spokes G H w = 6) ∨
      (bareDegree G w = 10 ∧ spokes G H w = 7) ∨
      (bareDegree G w = 11 ∧ spokes G H w = 6) := by
    have hbne12 : bareDegree G w ≠ 12 := by
      intro h12
      have := thirteen_thirteen_grade_twelve_spokes_le_five hG hNo14 hH hLow hSpokes
        hAlpha.le hwH h12
      omega
    have hble11 : bareDegree G w ≤ 11 := by omega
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
      · exact Or.inr (Or.inl ⟨hb10, hc7⟩)
      · have hc6 : spokes G H w = 6 := by
          have hcle8 : spokes G H w ≤ 8 := by omega
          have hcne8 : spokes G H w ≠ 8 := by
            intro h8
            exact hwNotP (mem_filter.mpr ⟨hwH, h8, hb10⟩)
          omega
        exact Or.inl ⟨hb10, hc6⟩
  -- master quantities
  have hF47 : (exclusiveLowSet G H P).card ≤ 47 :=
    le_trans (exclusive_lowSet_P_card_le_41 hG hNo14 hH hLow hSpokes hAlpha) (by norm_num)
  have hmaster := P_eight_master (G := G) (H := H) (I := I) hH hI hI13 hw6 hF47
  have hFge := P_eight_exclusive_ge_forty hG hNo14 hH hLow hSpokes hAlpha hQ hp8
  -- `d = 40 + c_w`
  have hd : (∑ v ∈ I ∩ H, spokes G H v) = 40 + spokes G H w := by
    rw [hIHdec, sum_union hIHdisj, sum_singleton]
    have hPsum : (∑ v ∈ I ∩ P, spokes G H v) = 40 := by
      have hEach : ∀ v ∈ I ∩ P, spokes G H v = 8 := by
        intro v hv
        exact (mem_filter.mp (mem_inter.mp hv).2).2.1
      rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hi5]
    rw [hPsum]
  -- `B ≤ 85 + b_w`
  have hBle : (∑ y ∈ I, bareDegree G y) ≤ 85 + bareDegree G w := by
    have hsplit := Finset.sum_sdiff (f := fun y => bareDegree G y)
      (show I ∩ H ⊆ I from inter_subset_left)
    have hHI : I \ (I ∩ H) = I \ H := by
      ext x
      simp only [mem_sdiff, mem_inter]
      tauto
    rw [hHI] at hsplit
    rw [hIHdec, sum_union hIHdisj, sum_singleton] at hsplit
    have hPsum : (∑ v ∈ I ∩ P, bareDegree G v) = 50 := by
      have hEach : ∀ v ∈ I ∩ P, bareDegree G v = 10 := by
        intro v hv
        exact (mem_filter.mp (mem_inter.mp hv).2).2.2
      rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hi5]
    have hLI : (I \ H).card = 7 := by
      have := card_sdiff_add_card_inter I H
      omega
    have hlow : (∑ v ∈ I \ H, bareDegree G v) ≤ 35 := by
      have hEach : ∀ v ∈ I \ H, bareDegree G v ≤ 5 := fun v hv => hLow v (mem_sdiff.mp hv).2
      have hsum := sum_le_sum hEach
      rw [sum_const, smul_eq_mul, hLI] at hsum
      exact hsum
    omega
  have hE : outsiderExcess G I ≤ bareDegree G w - 10 := by
    have h1 := outsiderExcess_add_95_le hNo14 hI hI13
    omega
  -- `e` bound from the contacts at the seven omitted highs
  have hraw : 10 + (bareDegree G w - spokes G H w) +
      ((exclusiveLowSet G H P) ∩ I).card ≤ 14 + outsiderExcess G I := by
    let K := H \ I
    have hKsub : K ⊆ univ \ I := by
      intro x hx
      exact mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
    have hKcard : K.card = 7 := by
      change (H \ I).card = 7
      have hpart := card_sdiff_add_card_inter H I
      have hinter : H ∩ I = I ∩ H := inter_comm H I
      rw [hinter, hw6, hH] at hpart
      omega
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
        fun v hv => P_contacts_high_two (mem_inter.mp hv).2
      rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hi5]
    have hhigh : (∑ p ∈ K, bareContacts G (I ∩ H) p) =
        10 + (bareDegree G w - spokes G H w) := by
      rw [hhighEq, sum_congr rfl hKv, hIHdec, sum_union hIHdisj, sum_singleton, hPsum2]
      have hsplitw := bareContacts_partition (G := G) (I := univ) (H := H) w
      have hsp : bareContacts G (univ \ H) w = spokes G H w := rfl
      have hhi : bareContacts G (univ ∩ H) w = bareContacts G H w := by rw [univ_inter]
      have hdeg : bareContacts G univ w = bareDegree G w := rfl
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
          exact card_pos.mpr ⟨p, mem_filter.mpr ⟨hpK, bare_symm_five hpx⟩⟩
        have := sum_le_sum hEach
        rw [sum_const, smul_eq_mul, mul_one] at this
        exact this
      exact (h1.trans (sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G K x) hsub
        (fun _ _ _ => Nat.zero_le _))).trans
        (le_of_eq (sum_bareContacts_comm (I \ H) K))
    have hlowEq : (∑ p ∈ K, bareContacts G (I \ H) p) = ∑ u ∈ I \ H, bareContacts G K u :=
      sum_bareContacts_comm K (I \ H)
    have htotlower : 10 + (bareDegree G w - spokes G H w) +
        ((exclusiveLowSet G H P) ∩ I).card ≤ ∑ p ∈ K, bareContacts G I p := by
      rw [htotEq, hhigh]
      exact Nat.add_le_add_left hlowpart _
    exact htotlower.trans hupper
  -- `F₀ ≥ 12`
  have hF0 : 12 ≤ ∑ p ∈ P \ I, (exclusiveLows G H p).card := by
    have hp8' : P.card = 8 := hp8
    have hOcard : (P \ I).card = 3 := by
      have hPeq : P \ I = P \ (I ∩ P) := by
        ext x
        simp only [mem_sdiff, mem_inter]
        tauto
      rw [hPeq, card_sdiff_of_subset (show I ∩ P ⊆ P from inter_subset_right)]
      omega
    have hEach : ∀ p ∈ P \ I, 4 ≤ (exclusiveLows G H p).card := by
      intro p hp
      obtain ⟨I', T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le
        (mem_sdiff.mp hp).1
      exact (Nat.le_add_right 4 (spokeDeficit G H I')).trans T.exclusiveCount
    have hsum := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hOcard] at hsum
    omega
  have hF0' : 12 ≤ ∑ p ∈ (eightTenHighs G H) \ I, (exclusiveLows G H p).card := hF0
  have hFge' : 40 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card := hFge
  have hraw' : 10 + (bareDegree G w - spokes G H w) +
      ((exclusiveLowSet G H (eightTenHighs G H)) ∩ I).card ≤
        14 + outsiderExcess G I := hraw
  have hd' : (∑ v ∈ I ∩ H, spokes G H v) = 40 + spokes G H w := hd
  rcases hprofile with ⟨hb10, hc6⟩ | ⟨hb10, hc7⟩ | ⟨hb11, hc6⟩
  · omega
  · omega
  · omega

#print axioms P_eight_not_select_five

end Erdos151.Order67.ThirteenHighThirteen
