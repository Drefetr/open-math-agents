import Order67ThirteenHighThirteenPSevenPairs

/-!
# The edgeless induced graph on seven `(10,8)` highs is impossible

At `|P| = 7`, if the graph induced on `P` has no internal edges then every hub is
isolated in `G[P]`.  Its two high bare neighbours therefore lie outside `P`, and
since the terminal keeps both of them selected while omitting the hub itself, the
terminal selects at most `6 - 2 = 4` members of `P`.

The fifteen-P width count (`terminal_selected_P_card`) bounds the selected
`P`-count below by `6 - Δ`, so the spoke deficit at every hub is at least two.
The terminal's exclusive-low count then gives at least `4 + 2 = 6` exclusive lows
per hub, hence `F ≥ 6·7 = 42`, contradicting the exclusive-low cap `F ≤ 41`.

The `(11,7)` family is empty by `seven_eleven_empty`, so it does not have to be
carried as a hypothesis.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- Seven `(10,8)` highs whose induced graph is edgeless contradict the
exclusive-low cap. -/
theorem P_seven_no_edges_impossible_direct
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hp7 : (eightTenHighs G H).card = 7)
    (hEdgeless : ∀ u ∈ eightTenHighs G H, ∀ v ∈ eightTenHighs G H, ¬ G.Adj u v) :
    False := by
  classical
  let P := eightTenHighs G H
  have hQ : sevenElevenHighs G H = ∅ :=
    seven_eleven_empty hG hNo14 hH hLow hSpokes hAlpha
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  -- Every hub owns at least six exclusive lows.
  have hper : ∀ u ∈ P, 6 ≤ (exclusiveLows G H u).card := by
    intro u hu
    -- Every bare edge is an ordinary edge.
    have hIso : ∀ v ∈ P, ¬ Bare G u v := by
      intro v hv hBare
      exact hEdgeless u hu v hv hBare.1
    obtain ⟨Iu, T⟩ := eight_ten_thirteen_terminal hG hNo14 hH hLow hSpokes hAlpha.le hu
    -- The two high bare neighbours of `u` are selected outside `P`.
    have hNout : H.filter (Bare G u) ⊆ H \ P :=
      isolated_high_neighbours_outside hu hIso
    have hNsub : H.filter (Bare G u) ⊆ (Iu ∩ H) \ P := by
      intro v hv
      exact mem_sdiff.mpr ⟨T.oldHighs hv, (mem_sdiff.mp (hNout hv)).2⟩
    have hNcard : (H.filter (Bare G u)).card = 2 := P_high_contacts_eq_two hu
    have hXge : 2 ≤ ((Iu ∩ H) \ P).card :=
      le_trans (le_of_eq hNcard.symm) (card_le_card hNsub)
    -- Hence the terminal selects at most four members of `P`.
    have hInter : (Iu ∩ H) ∩ P = Iu ∩ P := by
      ext x
      simp only [mem_inter]
      tauto
    have hcard := card_sdiff_add_card_inter (Iu ∩ H) P
    rw [hInter] at hcard
    have hw : (Iu ∩ H).card = 6 := T.width
    have hPle4 : (Iu ∩ P).card ≤ 4 := by omega
    -- The width count forces a deficit of at least two.
    have hsel : 6 - spokeDeficit G H Iu ≤ (Iu ∩ P).card := by
      have h := terminal_selected_P_card (G := G) (H := H)
        hG hNo14 hH hLow hSpokes hAlpha hQ hu T
      simpa only [P] using h
    have hDelta : 2 ≤ spokeDeficit G H Iu := by omega
    have hec := T.exclusiveCount
    omega
  -- Sum the per-hub bound and dominate by the exclusive-low set.
  have hsum : 6 * P.card ≤ ∑ u ∈ P, (exclusiveLows G H u).card := by
    have h := sum_le_sum hper
    rw [sum_const, smul_eq_mul] at h
    have hp7' : P.card = 7 := hp7
    omega
  have hunion := sum_exclusiveLows_le_exclusiveLowSet (G := G) (H := H) (X := P) hPsubH
  have hFge : 42 ≤ (exclusiveLowSet G H P).card := by
    have h := hsum.trans hunion
    have hp7' : P.card = 7 := hp7
    omega
  have hFle : (exclusiveLowSet G H P).card ≤ 41 := by
    have h := exclusive_lowSet_P_card_le_41 hG hNo14 hH hLow hSpokes hAlpha
    simpa only [P] using h
  omega

open Classical in
theorem P_seven_no_edges_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (_hPure : ∀ u, 9 ≤ bareDegree G u → PureAt G u)
    (hp7 : (eightTenHighs G H).card = 7)
    (hEdgeless : ∀ u ∈ eightTenHighs G H, ∀ v ∈ eightTenHighs G H, ¬ G.Adj u v) :
    False :=
  P_seven_no_edges_impossible_direct hG hNo14 hH hLow hSpokes hAlpha hp7 hEdgeless

#print axioms P_seven_no_edges_impossible

end Erdos151.Order67.ThirteenHighThirteen
