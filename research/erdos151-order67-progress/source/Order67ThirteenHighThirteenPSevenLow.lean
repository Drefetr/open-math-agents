import Order67ThirteenHighThirteenPIndep

/-!
# The `p = 7` independence-five floor

At `|P| = 7` with `α(G[P]) = 5`, every hub has `b_u ≤ 5`, and if at least three
hubs have `b_u ≤ 4`, then `Σ max(d_out, 6 - b) ≥ 3·2 + 4·1 = 10`, giving
`F ≥ 4·7 + 10 = 38`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
theorem P_seven_F_ge_38_of_three_low
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    (b : Fin 67 → ℕ)
    (hb : ∀ (u : Fin 67) (hu : u ∈ eightTenHighs G H) (Iu : Finset (Fin 67)),
      EightTenThirteenTerminal G H u Iu → (Iu ∩ eightTenHighs G H).card ≤ b u)
    (hb5 : ∀ u ∈ eightTenHighs G H, b u ≤ 5)
    (hthree : ∃ T : Finset (Fin 67), T ⊆ eightTenHighs G H ∧ T.card = 3 ∧
      ∀ u ∈ T, b u ≤ 4) :
    38 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  obtain ⟨T, hTsub, hTcard, hT4⟩ := hthree
  have hmax := F_ge_four_p_add_sum_max hG hNo14 hH hLow hSpokes hAlpha hQ b hb
  have hsum10 : 10 ≤ ∑ u ∈ eightTenHighs G H,
      max (bareContacts G (H \ eightTenHighs G H) u) (6 - b u) := by
    have hge : (∑ u ∈ eightTenHighs G H, (6 - b u)) ≤
        ∑ u ∈ eightTenHighs G H,
          max (bareContacts G (H \ eightTenHighs G H) u) (6 - b u) :=
      sum_le_sum (fun u _ => le_max_right _ _)
    have h10 : 10 ≤ ∑ u ∈ eightTenHighs G H, (6 - b u) := by
      have hsplit := Finset.sum_sdiff (f := fun u => 6 - b u) hTsub
      have hTsum : 6 ≤ ∑ u ∈ T, (6 - b u) := by
        have hEach : ∀ u ∈ T, 2 ≤ 6 - b u := by
          intro u hu
          have := hT4 u hu
          omega
        have h := sum_le_sum hEach
        rw [sum_const, smul_eq_mul, hTcard] at h
        omega
      have hRsum : 4 ≤ ∑ u ∈ eightTenHighs G H \ T, (6 - b u) := by
        have hEach : ∀ u ∈ eightTenHighs G H \ T, 1 ≤ 6 - b u := by
          intro u hu
          have := hb5 u (mem_sdiff.mp hu).1
          omega
        have h := sum_le_sum hEach
        rw [sum_const, smul_eq_mul, mul_one] at h
        have hRcard : (eightTenHighs G H \ T).card = 4 := by
          rw [card_sdiff_of_subset hTsub, hp7, hTcard]
        omega
      omega
    omega
  have hp7' : (eightTenHighs G H).card = 7 := hp7
  omega

#print axioms P_seven_F_ge_38_of_three_low

end Erdos151.Order67.ThirteenHighThirteen
