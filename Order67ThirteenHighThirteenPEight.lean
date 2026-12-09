import Order67ThirteenHighThirteenPSix

/-!
# The `(10,8)` family has at most eight members

For `u ∈ P = (10,8)` let `d_out(u)` be the number of its high bare neighbours
outside `P`.  A terminal about `u` selects both of its high neighbours and at
least `6 - Δ` members of `P`, so `d_out(u) <= Δ`; the exclusive-low count of the
terminal therefore dominates `4 + d_out(u)`, and `F >= 4|P| + Σ d_out`.

If `|P| >= 9`, either every terminal has `Δ >= 1`, in which case `F >= 5|P| >= 45`,
or some terminal has `Δ = 0`.  That terminal selects six independent members of
`P`.  Their twelve high bare edges leave at most `2(|P| - 6)` inside `P`, giving
`Σ d_out >= 24 - 2|P|` and hence `F >= 2|P| + 24 >= 42`.  Both contradict the
capacity bound `F <= 41`.  Therefore `|P| <= 8`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- A member of `P` has exactly two high bare contacts. -/
theorem P_high_contacts_eq_two
    {u : Fin 67} (hu : u ∈ eightTenHighs G H) :
    bareContacts G H u = 2 := by
  classical
  obtain ⟨-, hu8, hu10⟩ := mem_filter.mp hu
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  have hCut2 := (bare_row_cut (G := G) (H := H) u).2
  change (bareRow G u ∩ H).card + spokes G H u = bareDegree G u at hCut
  change (bareRow G u ∩ H).card = bareContacts G H u at hCut2
  omega

open Classical in
/-- The exclusive lows of `P` dominate `4|P|` plus the total outgoing high
count of `P`. -/
theorem P_exclusive_ge_four_p_add_dOut
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) :
    4 * (eightTenHighs G H).card +
        ∑ u ∈ eightTenHighs G H, bareContacts G (H \ eightTenHighs G H) u ≤
      (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hterm : ∀ u ∈ P, ∃ I : Finset (Fin 67), EightTenThirteenTerminal G H u I :=
    fun u hu => eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  choose I hTI using hterm
  have hper (u : Fin 67) (hu : u ∈ P) :
      4 + bareContacts G (H \ P) u ≤ (exclusiveLows G H u).card := by
    have hex := (hTI u hu).exclusiveCount
    have hnonP := nonP_card_le_spokeDeficit hG hNo14 hH hLow hSpokes hAlpha hQ
      (hTI u hu).independent (hTI u hu).width (hTI u hu).highSum
    have hsub : (H \ P).filter (Bare G u) ⊆ (I u hu ∩ H) \ P := by
      intro x hx
      obtain ⟨hxHP, hxB⟩ := mem_filter.mp hx
      have hxH := (mem_sdiff.mp hxHP).1
      have hxNotP := (mem_sdiff.mp hxHP).2
      exact mem_sdiff.mpr ⟨(hTI u hu).oldHighs (mem_filter.mpr ⟨hxH, hxB⟩), hxNotP⟩
    have hle := card_le_card hsub
    have hA := card_sdiff_add_card_inter (I u hu ∩ H) P
    have hInter : (I u hu ∩ H) ∩ P = I u hu ∩ P := by
      ext x
      simp only [mem_inter]
      tauto
    have hPP : I u hu ∩ P = I u hu ∩ eightTenHighs G H := rfl
    have hd : bareContacts G (H \ P) u ≤ spokeDeficit G H (I u hu) := by
      rw [hInter, hPP] at hA
      change ((H \ P).filter (Bare G u)).card ≤ spokeDeficit G H (I u hu)
      omega
    omega
  have hsumle : (∑ u ∈ P, (4 + bareContacts G (H \ P) u)) ≤
      ∑ u ∈ P, (exclusiveLows G H u).card := sum_le_sum hper
  have hunion := sum_exclusiveLows_le_exclusiveLowSet (G := G) (H := H) (X := P) hPsubH
  have hfour : (∑ u ∈ P, (4 + bareContacts G (H \ P) u)) =
      4 * P.card + ∑ u ∈ P, bareContacts G (H \ P) u := by
    rw [sum_add_distrib, sum_const, smul_eq_mul]
    ring
  have hthis := hsumle.trans hunion
  rw [hfour] at hthis
  simpa only [P] using hthis

open Classical in
/-- The exclusive lows of `P` number at most `41`. -/
theorem exclusive_lowSet_P_card_le_41
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13) :
    (exclusiveLowSet G H (eightTenHighs G H)).card ≤ 41 := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  obtain ⟨I0, hI0⟩ := G.exists_isNIndepSet_indepNum
  have hI0card : I0.card = 13 := by rw [hI0.card_eq, hAlpha]
  have hI0ind : G.IsIndepSet I0 := hI0.isIndepSet
  have hprof := thirteen_thirteen_profile hG hNo14 hH hAlpha hLow hSpokes hI0ind hI0card
  have ht6 : 6 ≤ (I0 ∩ H).card := hprof.2.1
  have hf13 : (I0 ∩ H).card ≤ 13 := (card_le_card inter_subset_right).trans_eq hH
  have hFbound := exclusive_low_card_le (H := H) (X := P) hNo14 hLow hPsubH hI0ind hI0card
  have hXInter : (P ∩ I0).card ≤ (I0 ∩ H).card := by
    apply card_le_card
    intro v hv
    exact mem_inter.mpr ⟨(mem_inter.mp hv).2, hPsubH (mem_inter.mp hv).1⟩
  change (exclusiveLowSet G H P).card ≤ 41
  omega

open Classical in
/-- If `P` is nonempty then `|P| <= 8`. -/
theorem P_card_le_eight
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) :
    (eightTenHighs G H).card ≤ 8 := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hFge : 4 * P.card + ∑ u ∈ P, bareContacts G (H \ P) u ≤
      (exclusiveLowSet G H P).card :=
    P_exclusive_ge_four_p_add_dOut hG hNo14 hH hLow hSpokes hAlpha hQ
  have hFle : (exclusiveLowSet G H P).card ≤ 41 :=
    exclusive_lowSet_P_card_le_41 hG hNo14 hH hLow hSpokes hAlpha
  by_cases hp8 : P.card ≤ 8
  · exact hp8
  have hp9 : 9 ≤ P.card := by
    have := not_le.mp hp8
    omega
  have hterm : ∀ u ∈ P, ∃ I : Finset (Fin 67), EightTenThirteenTerminal G H u I :=
    fun u hu => eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  choose I hTI using hterm
  have hUnion := sum_exclusiveLows_le_exclusiveLowSet (G := G) (H := H) (X := P) hPsubH
  by_cases hall : ∀ (u : Fin 67) (hu : u ∈ P), 1 ≤ spokeDeficit G H (I u hu)
  · -- every terminal has deficit at least one, so each gives five exclusive lows
    have h5per : ∀ u ∈ P, 5 ≤ (exclusiveLows G H u).card := by
      intro u hu
      have hex := (hTI u hu).exclusiveCount
      have hd := hall u hu
      omega
    have h5sum : 5 * P.card ≤ ∑ u ∈ P, (exclusiveLows G H u).card := by
      have := sum_le_sum h5per
      rw [sum_const, smul_eq_mul] at this
      omega
    have : 5 * P.card ≤ (exclusiveLowSet G H P).card := h5sum.trans hUnion
    omega
  · -- some terminal has deficit zero
    push Not at hall
    obtain ⟨u0, hu0, hdelta0⟩ := hall
    have hD0 : spokeDeficit G H (I u0 hu0) = 0 := by omega
    let S := I u0 hu0 ∩ P
    have hSsubP : S ⊆ P := inter_subset_right
    have hSsubH : S ⊆ H := hSsubP.trans hPsubH
    have hsel := selected_P_card_ge_six_sub_deficit hG hNo14 hH hLow hSpokes hAlpha hQ
      (hTI u0 hu0).independent (hTI u0 hu0).width (hTI u0 hu0).highSum
    have hSle : S.card ≤ 6 := by
      rw [← (hTI u0 hu0).width]
      exact card_le_card (show S ⊆ I u0 hu0 ∩ H from inter_subset_inter_left hPsubH)
    have hS6 : S.card = 6 := by
      have hge : 6 ≤ S.card := by
        have := hsel
        rw [hD0] at this
        simpa only [S] using this
      omega
    -- sum of the high contacts of the six selected members of `P`
    have hcontacts : (∑ u ∈ S, bareContacts G H u) = 12 := by
      have hEach : ∀ u ∈ S, bareContacts G H u = 2 := by
        intro u hu
        exact P_high_contacts_eq_two (hSsubP hu)
      rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hS6]
    have hswapH : (∑ u ∈ S, bareContacts G H u) = ∑ v ∈ H, bareContacts G S v :=
      sum_bareContacts_comm S H
    have hsplitH := Finset.sum_sdiff (f := fun v => bareContacts G S v) hPsubH
    have hsplitP := Finset.sum_sdiff (f := fun v => bareContacts G S v) hSsubP
    -- the six selected members contribute no high contacts among themselves
    have hSzero : (∑ v ∈ S, bareContacts G S v) = 0 := by
      apply sum_eq_zero
      intro v hv
      have hvI : v ∈ I u0 hu0 := (mem_inter.mp hv).1
      apply card_eq_zero.mpr
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hxS, hxv⟩ := mem_filter.mp hx
      have hxI : x ∈ I u0 hu0 := (mem_inter.mp hxS).1
      exact (hTI u0 hu0).independent hvI hxI hxv.1.ne hxv.1
    -- at most two contacts to each of the other `p - 6` members of `P`
    have hPle2 : (∑ v ∈ P \ S, bareContacts G S v) ≤ ∑ v ∈ P \ S, 2 := by
      apply sum_le_sum
      intro v hv
      have hvP : v ∈ P := (mem_sdiff.mp hv).1
      calc bareContacts G S v ≤ bareContacts G H v :=
            card_le_card (fun x hx =>
              mem_filter.mpr ⟨hSsubH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
        _ = 2 := P_high_contacts_eq_two hvP
    have hPcard : (P \ S).card = P.card - 6 := by
      rw [card_sdiff_of_subset hSsubP, hS6]
    have hP2 : (∑ v ∈ P \ S, (2 : ℕ)) = 2 * (P.card - 6) := by
      rw [sum_const, smul_eq_mul, hPcard, Nat.mul_comm]
    -- isolate the contacts leaving `P`
    have hOutGe : 24 - 2 * P.card ≤ ∑ v ∈ H \ P, bareContacts G S v := by
      rw [← hsplitP, hSzero, Nat.add_zero] at hsplitH
      rw [hcontacts] at hswapH
      rw [← hswapH] at hsplitH
      omega
    -- swap back to the outgoing counts of the selected members
    have hswapOut : (∑ u ∈ S, bareContacts G (H \ P) u) =
        ∑ v ∈ H \ P, bareContacts G S v :=
      sum_bareContacts_comm S (H \ P)
    have hSge : 24 - 2 * P.card ≤ ∑ u ∈ S, bareContacts G (H \ P) u := by
      rw [hswapOut]
      exact hOutGe
    have hPge : 24 - 2 * P.card ≤ ∑ u ∈ P, bareContacts G (H \ P) u := by
      have hsub := sum_le_sum_of_subset_of_nonneg (f := fun u => bareContacts G (H \ P) u)
        hSsubP (fun _ _ _ => Nat.zero_le _)
      omega
    have : 42 ≤ (exclusiveLowSet G H P).card := by
      have := hFge
      omega
    omega

#print axioms P_high_contacts_eq_two
#print axioms P_exclusive_ge_four_p_add_dOut
#print axioms exclusive_lowSet_P_card_le_41
#print axioms P_card_le_eight

open Classical in
/-- Six independent members of `P` send at least `24 - 2|P|` bare high contacts
out of `P`. -/
theorem six_selected_out_ge
    {I0 : Finset (Fin 67)} (hI0 : G.IsIndepSet I0)
    (hS6 : (I0 ∩ eightTenHighs G H).card = 6) :
    24 - 2 * (eightTenHighs G H).card ≤
      ∑ u ∈ I0 ∩ eightTenHighs G H,
        bareContacts G (H \ eightTenHighs G H) u := by
  classical
  let P := eightTenHighs G H
  let S := I0 ∩ P
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hSsubP : S ⊆ P := inter_subset_right
  have hSsubH : S ⊆ H := hSsubP.trans hPsubH
  have hS6' : S.card = 6 := hS6
  have hcontacts : (∑ u ∈ S, bareContacts G H u) = 12 := by
    have hEach : ∀ u ∈ S, bareContacts G H u = 2 := by
      intro u hu
      exact P_high_contacts_eq_two (hSsubP hu)
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul, hS6']
  have hswapH : (∑ u ∈ S, bareContacts G H u) = ∑ v ∈ H, bareContacts G S v :=
    sum_bareContacts_comm S H
  have hsplitH := Finset.sum_sdiff (f := fun v => bareContacts G S v) hPsubH
  have hsplitP := Finset.sum_sdiff (f := fun v => bareContacts G S v) hSsubP
  have hSzero : (∑ v ∈ S, bareContacts G S v) = 0 := by
    apply sum_eq_zero
    intro v hv
    have hvI : v ∈ I0 := (mem_inter.mp hv).1
    apply card_eq_zero.mpr
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    obtain ⟨hxS, hxv⟩ := mem_filter.mp hx
    have hxI : x ∈ I0 := (mem_inter.mp hxS).1
    exact hI0 hvI hxI hxv.1.ne hxv.1
  have hPle2 : (∑ v ∈ P \ S, bareContacts G S v) ≤ ∑ v ∈ P \ S, 2 := by
    apply sum_le_sum
    intro v hv
    have hvP : v ∈ P := (mem_sdiff.mp hv).1
    calc bareContacts G S v ≤ bareContacts G H v :=
          card_le_card (fun x hx =>
            mem_filter.mpr ⟨hSsubH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
      _ = 2 := P_high_contacts_eq_two hvP
  have hPcard : (P \ S).card = P.card - 6 := by
    rw [card_sdiff_of_subset hSsubP, hS6']
  have hPge6 : 6 ≤ P.card := by
    rw [← hS6']
    exact card_le_card hSsubP
  have hP2 : (∑ v ∈ P \ S, (2 : ℕ)) = 2 * (P.card - 6) := by
    rw [sum_const, smul_eq_mul, hPcard, Nat.mul_comm]
  have hOutGe : 24 - 2 * P.card ≤ ∑ v ∈ H \ P, bareContacts G S v := by
    have hH12 : (∑ v ∈ H, bareContacts G S v) = 12 := by
      rw [← hswapH, hcontacts]
    have hP0 : (∑ v ∈ P, bareContacts G S v) = ∑ v ∈ P \ S, bareContacts G S v := by
      rw [← hsplitP, hSzero, Nat.add_zero]
    rw [hP0, hH12] at hsplitH
    omega
  have hswapOut : (∑ u ∈ S, bareContacts G (H \ P) u) =
      ∑ v ∈ H \ P, bareContacts G S v :=
    sum_bareContacts_comm S (H \ P)
  rw [hswapOut]
  exact hOutGe

open Classical in
/-- With eight members of `P`, the exclusive lows of `P` number at least `40`. -/
theorem P_eight_exclusive_ge_forty
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp8 : (eightTenHighs G H).card = 8) :
    40 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hp8' : P.card = 8 := hp8
  change 40 ≤ (exclusiveLowSet G H P).card
  have hFge : 4 * P.card + ∑ u ∈ P, bareContacts G (H \ P) u ≤
      (exclusiveLowSet G H P).card :=
    P_exclusive_ge_four_p_add_dOut hG hNo14 hH hLow hSpokes hAlpha hQ
  have hterm : ∀ u ∈ P, ∃ I : Finset (Fin 67), EightTenThirteenTerminal G H u I :=
    fun u hu => eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  choose I hTI using hterm
  have hUnion := sum_exclusiveLows_le_exclusiveLowSet (G := G) (H := H) (X := P) hPsubH
  by_cases hall : ∀ (u : Fin 67) (hu : u ∈ P), 1 ≤ spokeDeficit G H (I u hu)
  · have h5per : ∀ u ∈ P, 5 ≤ (exclusiveLows G H u).card := by
      intro u hu
      have hex := (hTI u hu).exclusiveCount
      have hd := hall u hu
      omega
    have h5sum : 5 * P.card ≤ ∑ u ∈ P, (exclusiveLows G H u).card := by
      have := sum_le_sum h5per
      rw [sum_const, smul_eq_mul] at this
      omega
    have : 5 * P.card ≤ (exclusiveLowSet G H P).card := h5sum.trans hUnion
    omega
  · push Not at hall
    obtain ⟨u0, hu0, hdelta0⟩ := hall
    have hD0 : spokeDeficit G H (I u0 hu0) = 0 := by omega
    let S := I u0 hu0 ∩ P
    have hSsubP : S ⊆ P := inter_subset_right
    have hSle : S.card ≤ 6 := by
      rw [← (hTI u0 hu0).width]
      exact card_le_card (show S ⊆ I u0 hu0 ∩ H from inter_subset_inter_left hPsubH)
    have hsel := selected_P_card_ge_six_sub_deficit hG hNo14 hH hLow hSpokes hAlpha hQ
      (hTI u0 hu0).independent (hTI u0 hu0).width (hTI u0 hu0).highSum
    have hS6 : S.card = 6 := by
      have hge : 6 ≤ S.card := by
        have := hsel
        rw [hD0] at this
        simpa only [S] using this
      omega
    have hout := six_selected_out_ge (G := G) (H := H) (I0 := I u0 hu0)
      (hTI u0 hu0).independent hS6
    have hout' : 24 - 2 * P.card ≤ ∑ u ∈ S, bareContacts G (H \ P) u := hout
    have hPge : 24 - 2 * P.card ≤ ∑ u ∈ P, bareContacts G (H \ P) u := by
      have hsub := sum_le_sum_of_subset_of_nonneg (f := fun u => bareContacts G (H \ P) u)
        hSsubP (fun _ _ _ => Nat.zero_le _)
      omega
    have : 40 ≤ (exclusiveLowSet G H P).card := by
      have := hFge
      omega
    exact this

open Classical in
/-- With eight members of `P`, every maximum thirteen-set has exactly six highs. -/
theorem P_eight_width_six
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp8 : (eightTenHighs G H).card = 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    (I ∩ H).card = 6 := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hFge : 40 ≤ (exclusiveLowSet G H P).card :=
    P_eight_exclusive_ge_forty hG hNo14 hH hLow hSpokes hAlpha hQ hp8
  have hprof := thirteen_thirteen_profile hG hNo14 hH hAlpha hLow hSpokes hI hI13
  have ht6 : 6 ≤ (I ∩ H).card := hprof.2.1
  have hf13 : (I ∩ H).card ≤ 13 := (card_le_card inter_subset_right).trans_eq hH
  have hFbound := exclusive_low_card_le (H := H) (X := P) hNo14 hLow hPsubH hI hI13
  have hXInter : (P ∩ I).card ≤ (I ∩ H).card := by
    apply card_le_card
    intro v hv
    exact mem_inter.mpr ⟨(mem_inter.mp hv).2, hPsubH (mem_inter.mp hv).1⟩
  change (I ∩ H).card = 6
  omega

#print axioms six_selected_out_ge
#print axioms P_eight_exclusive_ge_forty
#print axioms P_eight_width_six

open Classical in
/-- With eight members of `P`, every maximum thirteen-set selects at least five
members of `P`.  This is the capacity bound `F ≤ 35 + i` together with `F ≥ 40`. -/
theorem P_eight_selected_ge_five
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp8 : (eightTenHighs G H).card = 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    5 ≤ (I ∩ eightTenHighs G H).card := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hw : (I ∩ H).card = 6 := P_eight_width_six hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI hI13
  have hFge : 40 ≤ (exclusiveLowSet G H P).card :=
    P_eight_exclusive_ge_forty hG hNo14 hH hLow hSpokes hAlpha hQ hp8
  have hFbound := exclusive_low_card_le (H := H) (X := P) hNo14 hLow hPsubH hI hI13
  rw [hw] at hFbound
  change 5 ≤ (I ∩ P).card
  have hi : (P ∩ I).card = (I ∩ P).card := congrArg Finset.card (inter_comm P I)
  omega

#print axioms P_eight_selected_ge_five

end Erdos151.Order67.ThirteenHighThirteen
