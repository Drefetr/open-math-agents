import Order67ThirteenHighThirteenPEightDone

/-!
# The deficit forced by the independence of `G[P]`

For `u ∈ P`, the terminal's selected `P`-set `I_u ∩ P` is independent and
contains the `P`-neighbours of `u`.  Since a terminal with six highs and high
bare-degree sum at least `60` selects at least `6 - Δ_u` members of `P`, we get
`6 - Δ_u ≤ |I_u ∩ P|`.

Consequently, if every independent subset of `P` has at most four vertices,
then every `Δ_u ≥ 2` and `F ≥ 6|P|`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- An independent terminal at `u ∈ P` contains an independent subset of `P`
of size at least `6 - Δ`. -/
theorem terminal_selected_P_card
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} (_hu : u ∈ eightTenHighs G H)
    {Iu : Finset (Fin 67)} (T : EightTenThirteenTerminal G H u Iu) :
    6 - spokeDeficit G H Iu ≤ (Iu ∩ eightTenHighs G H).card :=
  selected_P_card_ge_six_sub_deficit hG hNo14 hH hLow hSpokes hAlpha hQ
    T.independent T.width T.highSum

open Classical in
/-- If every independent subset of `P` has at most four vertices, then every
`(10,8)` high owns at least six exclusive lows. -/
theorem six_le_exclusiveLows_of_indep_le_four
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hIndep4 : ∀ J : Finset (Fin 67), G.IsIndepSet J → J ⊆ eightTenHighs G H → J.card ≤ 4) :
    ∀ u ∈ eightTenHighs G H, 6 ≤ (exclusiveLows G H u).card := by
  classical
  intro u hu
  obtain ⟨Iu, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  have hex := T.exclusiveCount
  have hsel := terminal_selected_P_card hG hNo14 hH hLow hSpokes hAlpha hQ hu T
  have hindep : G.IsIndepSet (Iu ∩ eightTenHighs G H) := by
    intro a ha b hb hne hab
    have ha' : a ∈ Iu ∩ eightTenHighs G H := by simpa using ha
    have hb' : b ∈ Iu ∩ eightTenHighs G H := by simpa using hb
    exact T.independent (mem_inter.mp ha').1 (mem_inter.mp hb').1 hne hab
  have hle4 : (Iu ∩ eightTenHighs G H).card ≤ 4 := by
    have hindep' : G.IsIndepSet ((Iu ∩ eightTenHighs G H : Finset (Fin 67)) : Set (Fin 67)) := by
      rw [Finset.coe_inter]
      exact hindep
    exact hIndep4 (Iu ∩ eightTenHighs G H) hindep' inter_subset_right
  have hΔ : 2 ≤ spokeDeficit G H Iu := by
    have hs : 6 - spokeDeficit G H Iu ≤ (Iu ∩ eightTenHighs G H).card := hsel
    omega
  omega

open Classical in
/-- If every independent subset of `P` has at most four vertices then
`F ≥ 6|P|`. -/
theorem F_ge_six_p_of_indep_le_four
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hIndep4 : ∀ J : Finset (Fin 67), G.IsIndepSet J → J ⊆ eightTenHighs G H → J.card ≤ 4) :
    6 * (eightTenHighs G H).card ≤
      (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  have hPsubH : (eightTenHighs G H) ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hper := six_le_exclusiveLows_of_indep_le_four hG hNo14 hH hLow hSpokes hAlpha hQ hIndep4
  have hsum : 6 * (eightTenHighs G H).card ≤
      ∑ u ∈ eightTenHighs G H, (exclusiveLows G H u).card := by
    have h := sum_le_sum hper
    rw [sum_const, smul_eq_mul] at h
    omega
  have hunion := sum_exclusiveLows_le_exclusiveLowSet (G := G) (H := H) (X := eightTenHighs G H) hPsubH
  exact hsum.trans hunion

#print axioms terminal_selected_P_card
#print axioms six_le_exclusiveLows_of_indep_le_four
#print axioms F_ge_six_p_of_indep_le_four

open Classical in
/-- The outgoing high contacts of `P` total twice the cardinality minus the
internal bare contacts. -/
theorem sum_dOut_eq_internal :
    (∑ u ∈ eightTenHighs G H, bareContacts G (H \ eightTenHighs G H) u) =
      2 * (eightTenHighs G H).card -
        ∑ u ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) u := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hout : ∀ u ∈ P, bareContacts G (H \ P) u = 2 - bareContacts G P u :=
    fun u hu => P_out_eq_two_sub (G := G) (H := H) (u := u) hu
  have hterm2 : ∀ u ∈ P, bareContacts G P u ≤ 2 := by
    intro u hu
    have hle : bareContacts G P u ≤ bareContacts G H u := by
      apply card_le_card
      intro x hx
      exact mem_filter.mpr ⟨hPsubH (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩
    have := P_high_contacts_eq_two (G := G) (H := H) (u := u) hu
    omega
  rw [sum_congr rfl hout]
  rw [Finset.sum_tsub_distrib (s := P) (f := fun _ => 2)
    (g := fun u => bareContacts G P u) hterm2]
  rw [sum_const, smul_eq_mul, Nat.mul_comm]

open Classical in
/-- A bound on the internal bare contacts of `P` bounds `F` from below. -/
theorem F_ge_of_internal_le
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {c : ℕ}
    (hInt : (∑ u ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) u) ≤ c) :
    4 * (eightTenHighs G H).card + (2 * (eightTenHighs G H).card - c) ≤
      (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  let P := eightTenHighs G H
  have hFge : 4 * P.card + ∑ u ∈ P, bareContacts G (H \ P) u ≤
      (exclusiveLowSet G H P).card :=
    P_exclusive_ge_four_p_add_dOut hG hNo14 hH hLow hSpokes hAlpha hQ
  have hsum := sum_dOut_eq_internal (G := G) (H := H)
  change (∑ u ∈ P, bareContacts G (H \ P) u) =
    2 * P.card - ∑ u ∈ P, bareContacts G P u at hsum
  change (∑ u ∈ P, bareContacts G P u) ≤ c at hInt
  change 4 * P.card + (2 * P.card - c) ≤ (exclusiveLowSet G H P).card
  omega

#print axioms sum_dOut_eq_internal
#print axioms F_ge_of_internal_le

open Classical in
/-- At seven `P` highs with at most two internal bare edges, `F ≥ 38`. -/
theorem P_seven_F_ge_38_of_internal_le_four
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    (hInt : (∑ u ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) u) ≤ 4) :
    38 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card := by
  have h := F_ge_of_internal_le hG hNo14 hH hLow hSpokes hAlpha hQ hInt
  have hp7' : (eightTenHighs G H).card = 7 := hp7
  omega

open Classical in
/-- At six `P` highs with at most one internal bare edge, `F ≥ 34`. -/
theorem P_six_F_ge_34_of_internal_le_two
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp6 : (eightTenHighs G H).card = 6)
    (hInt : (∑ u ∈ eightTenHighs G H, bareContacts G (eightTenHighs G H) u) ≤ 2) :
    34 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card := by
  have h := F_ge_of_internal_le hG hNo14 hH hLow hSpokes hAlpha hQ hInt
  have hp6' : (eightTenHighs G H).card = 6 := hp6
  omega

open Classical in
/-- A uniform bound `k` on independent subsets of `P` forces every `(10,8)` high
to own at least `10 - k` exclusive lows. -/
theorem exclusiveLows_ge_of_indep_le
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {k : ℕ} (hk : k ≤ 6)
    (hIndep : ∀ J : Finset (Fin 67), G.IsIndepSet J → J ⊆ eightTenHighs G H → J.card ≤ k) :
    ∀ u ∈ eightTenHighs G H, 10 - k ≤ (exclusiveLows G H u).card := by
  classical
  intro u hu
  obtain ⟨Iu, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
  have hex := T.exclusiveCount
  have hsel := terminal_selected_P_card hG hNo14 hH hLow hSpokes hAlpha hQ hu T
  have hindep : G.IsIndepSet (Iu ∩ eightTenHighs G H) := by
    intro a ha b hb hne hab
    have ha' : a ∈ Iu ∩ eightTenHighs G H := by simpa using ha
    have hb' : b ∈ Iu ∩ eightTenHighs G H := by simpa using hb
    exact T.independent (mem_inter.mp ha').1 (mem_inter.mp hb').1 hne hab
  have hindep' : G.IsIndepSet ((Iu ∩ eightTenHighs G H : Finset (Fin 67)) : Set (Fin 67)) := by
    rw [Finset.coe_inter]
    exact hindep
  have hle := hIndep (Iu ∩ eightTenHighs G H) hindep' inter_subset_right
  have hΔ : 6 - k ≤ spokeDeficit G H Iu := by
    have hs : 6 - spokeDeficit G H Iu ≤ (Iu ∩ eightTenHighs G H).card := hsel
    omega
  omega

open Classical in
/-- `F ≥ (10 - k)|P|` from a bound `k` on independent subsets of `P`. -/
theorem F_ge_of_indep_le
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {k : ℕ} (hk : k ≤ 6)
    (hIndep : ∀ J : Finset (Fin 67), G.IsIndepSet J → J ⊆ eightTenHighs G H → J.card ≤ k) :
    (10 - k) * (eightTenHighs G H).card ≤
      (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  have hPsubH : (eightTenHighs G H) ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hper := exclusiveLows_ge_of_indep_le hG hNo14 hH hLow hSpokes hAlpha hQ hk hIndep
  have hsum : (10 - k) * (eightTenHighs G H).card ≤
      ∑ u ∈ eightTenHighs G H, (exclusiveLows G H u).card := by
    have h := sum_le_sum hper
    rw [sum_const, smul_eq_mul] at h
    rw [Nat.mul_comm (eightTenHighs G H).card (10 - k)] at h
    exact h
  exact hsum.trans
    (sum_exclusiveLows_le_exclusiveLowSet (G := G) (H := H) (X := eightTenHighs G H) hPsubH)

#print axioms P_seven_F_ge_38_of_internal_le_four
#print axioms P_six_F_ge_34_of_internal_le_two
#print axioms exclusiveLows_ge_of_indep_le
#print axioms F_ge_of_indep_le

end Erdos151.Order67.ThirteenHighThirteen
