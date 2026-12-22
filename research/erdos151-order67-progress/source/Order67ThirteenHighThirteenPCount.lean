import Order67ThirteenHighThirteenQEmpty

/-!
# Counting selected `(10,8)` highs at independence thirteen

Once the `(11,7)` type is empty, every high outside `P = (10,8)` satisfies
`b + c <= 17`.  In an order-twelve terminal with six selected highs and high
bare-degree sum at least `60`, this makes the number of non-`P` selected highs
at most the spoke deficit `Δ`.  Consequently such a terminal selects at least
`6 - Δ` members of `P`.

Specialising the exclusive-low count to `P` also gives `4|P| <= F` and, with
the capacity bound, `|P| <= 10`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- A high outside `P` that is not a `(11,7)` high has `b + c <= 17`. -/
theorem nonP_high_sum_le_seventeen
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {v : Fin 67} (hvH : v ∈ H) (hvP : v ∉ eightTenHighs G H) :
    bareDegree G v + spokes G H v ≤ 17 := by
  classical
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  have hle18 : bareDegree G v + spokes G H v ≤ 18 :=
    c.grade_add_spokes_le_eighteen hAlpha.le hvH
  have hb13 : bareDegree G v ≤ 13 :=
    (bare_degree_le_independence_number G v).trans hAlpha.le
  have hs8 : spokes G H v ≤ 8 := hSpokes v hvH
  by_contra hbig
  have h18 : bareDegree G v + spokes G H v = 18 := by omega
  have hvPiff : v ∈ eightTenHighs G H ↔
      (spokes G H v = 8 ∧ bareDegree G v = 10) := by
    rw [show eightTenHighs G H =
      H.filter (fun v => spokes G H v = 8 ∧ bareDegree G v = 10) from rfl]
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hvH, h⟩⟩
  have hvQiff : v ∈ sevenElevenHighs G H ↔
      (spokes G H v = 7 ∧ bareDegree G v = 11) := by
    rw [show sevenElevenHighs G H =
      H.filter (fun v => spokes G H v = 7 ∧ bareDegree G v = 11) from rfl]
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨hvH, h⟩⟩
  have hs5 : 5 ≤ spokes G H v := by omega
  by_cases h5 : spokes G H v = 5
  · have := thirteen_thirteen_grade_thirteen_spokes_le_four hG hNo14 hH hLow hSpokes
      hAlpha.le hvH (by omega)
    omega
  by_cases h6 : spokes G H v = 6
  · have := thirteen_thirteen_grade_twelve_spokes_le_five hG hNo14 hH hLow hSpokes
      hAlpha.le hvH (by omega)
    omega
  by_cases h7 : spokes G H v = 7
  · have hvQ : v ∈ sevenElevenHighs G H := hvQiff.mpr ⟨h7, by omega⟩
    rw [hQ] at hvQ
    simp at hvQ
  · have h8 : spokes G H v = 8 := by omega
    exact hvP (hvPiff.mpr ⟨h8, by omega⟩)

open Classical in
/-- In an order-twelve terminal with six selected highs and high bare-degree sum
at least `60`, the non-`P` selected highs number at most the spoke deficit. -/
theorem nonP_card_le_spokeDeficit
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {I : Finset (Fin 67)} (_hI : G.IsIndepSet I)
    (hWidth : (I ∩ H).card = 6)
    (hHighSum : 60 ≤ ∑ v ∈ I ∩ H, bareDegree G v) :
    (I ∩ H).card - (I ∩ eightTenHighs G H).card ≤ spokeDeficit G H I := by
  classical
  let c : Erdos151.Order67.ManyHigh.Context G H := ⟨hG, hNo14, by omega, hLow, hSpokes⟩
  have hEnv (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v + spokes G H v ≤ 18 :=
    c.grade_add_spokes_le_eighteen hAlpha.le (mem_inter.mp hv).2
  have hpoint (v : Fin 67) (hv : v ∈ I ∩ H) :
      (if v ∈ eightTenHighs G H then 0 else 1) ≤
        18 - (bareDegree G v + spokes G H v) := by
    by_cases hvP : v ∈ eightTenHighs G H
    · rw [if_pos hvP]
      exact Nat.zero_le _
    · rw [if_neg hvP]
      have := nonP_high_sum_le_seventeen hG hNo14 hH hLow hSpokes hAlpha hQ
        (mem_inter.mp hv).2 hvP
      omega
  have hSumLe : (∑ v ∈ I ∩ H, (if v ∈ eightTenHighs G H then 0 else 1)) ≤
      ∑ v ∈ I ∩ H, (18 - (bareDegree G v + spokes G H v)) := sum_le_sum hpoint
  have hLHS : (∑ v ∈ I ∩ H, (if v ∈ eightTenHighs G H then 0 else 1)) =
      (I ∩ H).card - (I ∩ eightTenHighs G H).card := by
    have hfilter : (I ∩ H).filter (fun v => v ∈ eightTenHighs G H) =
        I ∩ eightTenHighs G H := by
      ext v
      simp only [mem_filter, mem_inter]
      constructor
      · rintro ⟨⟨hvI, _⟩, hvP⟩
        exact ⟨hvI, hvP⟩
      · rintro ⟨hvI, hvP⟩
        exact ⟨⟨hvI, (mem_filter.mp hvP).1⟩, hvP⟩
    have hsum : (∑ v ∈ I ∩ H, (if v ∈ eightTenHighs G H then 1 else 0)) =
        (I ∩ eightTenHighs G H).card := by
      rw [sum_boole, hfilter]
      simp
    have hcompl : (∑ v ∈ I ∩ H, (if v ∈ eightTenHighs G H then 0 else 1)) =
        ∑ v ∈ I ∩ H, (1 - (if v ∈ eightTenHighs G H then 1 else 0)) := by
      apply sum_congr rfl
      intro v _
      by_cases hvP : v ∈ eightTenHighs G H <;> simp [hvP]
    rw [hcompl]
    rw [Finset.sum_tsub_distrib (s := I ∩ H) (f := fun _ => 1)
      (g := fun v => if v ∈ eightTenHighs G H then 1 else 0)]
    · rw [sum_const, smul_eq_mul, hsum]
      simp
    · intro v _
      by_cases hvP : v ∈ eightTenHighs G H <;> simp [hvP]
  have hRHS : (∑ v ∈ I ∩ H, (18 - (bareDegree G v + spokes G H v))) =
      (I ∩ H).card * 18 -
        ((∑ v ∈ I ∩ H, bareDegree G v) + (∑ v ∈ I ∩ H, spokes G H v)) := by
    rw [Finset.sum_tsub_distrib (s := I ∩ H) (f := fun _ => 18)
      (g := fun v => bareDegree G v + spokes G H v) hEnv]
    rw [sum_add_distrib, sum_const, smul_eq_mul]
  have hD : spokeDeficit G H I =
      (I ∩ H).card * 8 - ∑ v ∈ I ∩ H, spokes G H v := by
    unfold spokeDeficit
    rw [Finset.sum_tsub_distrib (s := I ∩ H) (f := fun _ => 8)
      (g := fun v => spokes G H v)]
    · rw [sum_const, smul_eq_mul]
    · intro v hv
      exact hSpokes v (mem_inter.mp hv).2
  rw [hLHS, hRHS, hWidth] at hSumLe
  rw [hD, hWidth]
  omega

open Classical in
/-- An order-twelve terminal with `Δ` deficit and high sum at least `60` selects
at least `6 - Δ` members of `P`. -/
theorem selected_P_card_ge_six_sub_deficit
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I)
    (hWidth : (I ∩ H).card = 6)
    (hHighSum : 60 ≤ ∑ v ∈ I ∩ H, bareDegree G v) :
    6 - spokeDeficit G H I ≤ (I ∩ eightTenHighs G H).card := by
  have hle := nonP_card_le_spokeDeficit hG hNo14 hH hLow hSpokes hAlpha hQ hI hWidth hHighSum
  rw [hWidth] at hle
  have hsub : I ∩ eightTenHighs G H ⊆ I ∩ H := by
    intro v hv
    exact mem_inter.mpr ⟨(mem_inter.mp hv).1, (mem_filter.mp (mem_inter.mp hv).2).1⟩
  have hPle6 : (I ∩ eightTenHighs G H).card ≤ 6 := by
    rw [← hWidth]
    exact card_le_card hsub
  omega

open Classical in
/-- The `P` family owns at least `4|P|` exclusive lows once `Q` is empty. -/
theorem four_p_le_exclusive_lowSet_P
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) :
    4 * (eightTenHighs G H).card ≤ (exclusiveLowSet G H (eightTenHighs G H)).card := by
  classical
  have hbase := exclusive_lowSet_card_ge_four_p_six_q hG hNo14 hH hLow hSpokes hAlpha
  rw [hQ, union_empty] at hbase
  exact hbase

open Classical in
/-- With `Q` empty, `|P| <= 10`. -/
theorem P_card_le_ten
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅) :
    (eightTenHighs G H).card ≤ 10 := by
  classical
  obtain ⟨I0, hI0⟩ := G.exists_isNIndepSet_indepNum
  have hI0card : I0.card = 13 := by rw [hI0.card_eq, hAlpha]
  have hI0ind : G.IsIndepSet I0 := hI0.isIndepSet
  have hprof := thirteen_thirteen_profile hG hNo14 hH hAlpha hLow hSpokes hI0ind hI0card
  have ht6 : 6 ≤ (I0 ∩ H).card := hprof.2.1
  have hf13 : (I0 ∩ H).card ≤ 13 := (card_le_card inter_subset_right).trans_eq hH
  have hXH : eightTenHighs G H ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hFbound := exclusive_low_card_le (H := H) (X := eightTenHighs G H)
    hNo14 hLow hXH hI0ind hI0card
  have hXInter : (eightTenHighs G H ∩ I0).card ≤ (I0 ∩ H).card := by
    apply card_le_card
    intro v hv
    exact mem_inter.mpr ⟨(mem_inter.mp hv).2, hXH (mem_inter.mp hv).1⟩
  have hFge := four_p_le_exclusive_lowSet_P hG hNo14 hH hLow hSpokes hAlpha hQ
  omega

open Classical in
/-- An order-twelve `P` terminal selects at least four members of `P`. -/
theorem eight_ten_terminal_selects_four_P
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    {u : Fin 67} {I : Finset (Fin 67)}
    (T : EightTenThirteenTerminal G H u I) :
    4 ≤ (I ∩ eightTenHighs G H).card := by
  have hDelta : spokeDeficit G H I ≤ 2 := by
    have := T.budget
    omega
  have hsel := selected_P_card_ge_six_sub_deficit hG hNo14 hH hLow hSpokes hAlpha hQ
    T.independent T.width T.highSum
  omega

#print axioms nonP_high_sum_le_seventeen
#print axioms nonP_card_le_spokeDeficit
#print axioms selected_P_card_ge_six_sub_deficit
#print axioms eight_ten_terminal_selects_four_P
#print axioms four_p_le_exclusive_lowSet_P
#print axioms P_card_le_ten

end Erdos151.Order67.ThirteenHighThirteen
