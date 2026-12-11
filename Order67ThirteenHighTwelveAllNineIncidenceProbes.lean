import Order67ThirteenHighTwelveNoEightNineSixSuccessorChain
import Order67ThirteenHighTwelveNoEightAllNinePureProbe
import Order67ThirteenHighTwelveNoEightAllNineSevenATypes

/-! The actual six- and seven-spoke terminal sets give necessary low-incidence data. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)

structure AllNineProbe (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67))
    (v : Fin 67) (n width retained floor : ℕ) where
  high : Finset (Fin 67)
  low : Finset (Fin 67)
  high_subset : high ⊆ H
  low_subset : low ⊆ lows H
  independent : G.IsIndepSet (high ∪ low)
  omitted : v ∉ high
  width_eq : high.card = width
  order_eq : high.card + low.card = n
  retained_le : retained ≤ bareContacts G low v
  budget : floor + (∑ x ∈ H \ high, (bareContacts G high x + bareContacts G low x - 2)) ≤ 5 * n + 4 * width

open Classical in
theorem AllNineProbe.of_independent
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {v : Fin 67}
    {n width retained floor : ℕ}
    (ctx : ManyHigh.Context G H) (hB : ∀ x ∈ H, bareDegree G x = 9)
    (hJ : G.IsIndepSet J) (hJSize : J.card = n) (hWidth : (J ∩ H).card = width)
    (hvJ : v ∉ J) (hRet : retained ≤ bareContacts G (J \ H) v)
    (hFloor : floor ≤ effective G J) :
    Nonempty {P : AllNineProbe G H v n width retained floor //
      P.high = J ∩ H ∧ P.low = J \ H} := by
  let X := J ∩ H
  let L := J \ H
  have he : X ∪ L = J := by
    ext x
    change x ∈ (J ∩ H) ∪ (J \ H) ↔ x ∈ J
    simp only [mem_union, mem_inter, mem_sdiff]
    tauto
  refine ⟨⟨⟨X, L, inter_subset_right, ?_, ?_, ?_, hWidth,
    (Nat.add_comm _ _).trans ((card_sdiff_add_card_inter J H).trans hJSize), hRet, ?_⟩, rfl, rfl⟩⟩
  · exact fun x hx => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hx).2⟩
  · rw [← coe_union, he]; exact hJ
  · exact fun h => hvJ (mem_inter.mp h).1
  · have hSub : H \ X ⊆ univ \ J := fun x hx => by
      obtain ⟨hxH, hxX⟩ := mem_sdiff.mp hx
      exact mem_sdiff.mpr ⟨mem_univ _, fun h => hxX (mem_inter.mpr ⟨h,hxH⟩)⟩
    have hUp := sum_le_sum_of_subset_of_nonneg (f := fun x => bareContacts G J x - 2) hSub
      (fun _ _ _ => Nat.zero_le _)
    have hPart (x : Fin 67) : bareContacts G X x + bareContacts G L x = bareContacts G J x := by
      simpa only [Nat.add_comm] using (bareContacts_partition (G := G) (I := J) (H := H) x)
    simp only [hPart]
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
    have hBudget := independent_bare_sum_high_low_cap ctx.lowGrade (I := J) (r := 9)
      (fun x hx => (hB x (mem_inter.mp hx).2).le)
    have hCard := (card_sdiff_add_card_inter J H).trans hJSize
    change (∑ x ∈ J, bareDegree G x) ≤ 5 * (J \ H).card + 9 * (J ∩ H).card at hBudget
    change (∑ x ∈ H \ (J ∩ H), (bareContacts G J x - 2)) ≤ _ at hUp
    change floor + (∑ x ∈ H \ (J ∩ H), (bareContacts G J x - 2)) ≤ _
    omega

open Classical in
theorem rank_twelve_all_nine_seven_spoke_incidence_probe
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hB : ∀ x ∈ H, bareDegree G x = 9)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7) :
    ∃ P : AllNineProbe G H v 11 6 5 74,
      H.filter (Bare G v) ⊆ P.high ∧
      (∑ x ∈ P.high, (7 - spokes G H x)) ≤ 2 ∧
      ∀ x ∈ H \ P.high, bareContacts G P.high x ≤ 2 := by
  obtain ⟨J, hJ, hLocal, hJ11, hJ6, hKeep, hRet, hTot⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp hvH (hB v hvH) hv7
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  obtain ⟨P, hX, hL⟩ := AllNineProbe.of_independent ctx hB hJ hJ11 hJ6 hvJ hRet hFloor
  have hIn : H.filter (Bare G v) ⊆ P.high := by
    intro x hx
    obtain ⟨hxH,hvx⟩ := mem_filter.mp hx
    rw [hX]
    exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvx⟩, hxH⟩), hxH⟩
  have hDef := rank_twelve_eleven_retaining_five_deficit_le_two ctx hH hAlpha hSp hvH hJ hJ11 hRet
  refine ⟨P, hIn, hX.symm ▸ hDef, ?_⟩
  intro x hx
  have hxH := (mem_sdiff.mp hx).1
  by_cases h : x = v
  · subst x
    have hc := all_nine_bare_degree_cut hB hvH
    have hle : bareContacts G P.high v ≤ bareContacts G H v := card_le_card (filter_subset_filter _ P.high_subset)
    omega
  · have hxJ : x ∉ J := fun hin => (mem_sdiff.mp hx).2 (hX.symm ▸ mem_inter.mpr ⟨hin,hxH⟩)
    have hCap := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess ctx hH hAlpha
      hvH hJ hLocal hJ11 hJ6 hRet hTot (fun w hw => (hB w (mem_inter.mp hw).2).le) hxJ h
    have hs : bareContacts G P.high x ≤ bareContacts G J x := by
      rw [hX]
      exact card_le_card (filter_subset_filter _ inter_subset_left)
    omega

open Classical in
theorem rank_twelve_all_nine_six_spoke_incidence_probe
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hB : ∀ x ∈ H, bareDegree G x = 9)
    (hvH : v ∈ H) (hv6 : spokes G H v = 6) :
    (∃ P : AllNineProbe G H v 10 5 5 63, 3 ≤ bareContacts G P.high v) ∨
    (∃ P : AllNineProbe G H v 11 6 4 74, 3 ≤ bareContacts G P.high v) ∨
    (∃ P : AllNineProbe G H v 11 6 5 74, 2 ≤ bareContacts G P.high v) ∨
    (∃ P : AllNineProbe G H v 11 7 4 74, 3 ≤ bareContacts G P.high v) := by
  have hv9 := hB v hvH
  have hRowSum : (∑ x ∈ bareRow G v ∩ H, bareDegree G x) ≤ 28 := by
    have h := (bare_row_cut (G := G) (H := H) v).1
    change (bareRow G v ∩ H).card + spokes G H v = bareDegree G v at h
    have h3 : (bareRow G v ∩ H).card = 3 := by omega
    rw [show (∑ x ∈ bareRow G v ∩ H, bareDegree G x) = ∑ _x ∈ bareRow G v ∩ H, (9 : ℕ) from
      sum_congr rfl (fun x hx => hB x (mem_inter.mp hx).2), sum_const, smul_eq_mul, h3]
    decide
  have hWidth {J : Finset (Fin 67)} {n b : ℕ} (hJ : G.IsIndepSet J) (hJSize : J.card = n)
      (hFloor : b ≤ effective G J) (hvJ : v ∉ J) :
      b + (bareContacts G J v - 2) ≤ 5 * n + 4 * (J ∩ H).card := by
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ x ∈ J, bareDegree G x) = effective G J + _ at hRaw
    have hBudget := independent_bare_sum_high_low_cap ctx.lowGrade (I := J) (r := 9)
      (fun x hx => (hB x (mem_inter.mp hx).2).le)
    have hCard := (card_sdiff_add_card_inter J H).trans hJSize
    have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvJ⟩)
    omega
  rcases rank_twelve_no_eight_nine_six_successor_with_both_chains ctx hH hAlpha hSp hvH hv9 hv6 hRowSum with
    ⟨J, hJ, hLocal, hJ10, hWid, hRet, hTot, _⟩ |
    ⟨J, hJ, hLocal, hJ11, hWid, hRet, hTot, _⟩
  · have hFloor : 63 ≤ effective G J := effective_floor_at_local_ten ctx.fourFree ctx.no14 hJ hLocal hJ10
    have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
    have h := hWidth hJ hJ10 hFloor hvJ
    have hJ5 : (J ∩ H).card = 5 := by omega
    have hCard := (card_sdiff_add_card_inter J H).trans hJ10
    have hLow : bareContacts G (J \ H) v ≤ (J \ H).card := card_le_card (filter_subset _ _)
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    obtain ⟨P, hX, _⟩ := AllNineProbe.of_independent ctx hB hJ hJ10 hJ5 hvJ hRet hFloor
    exact Or.inl ⟨P, by rw [hX]; omega⟩
  · have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven ctx.fourFree ctx.no14 hJ hLocal hJ11
    have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
    have h := hWidth hJ hJ11 hFloor hvJ
    have hCard := (card_sdiff_add_card_inter J H).trans hJ11
    have hLow : bareContacts G (J \ H) v ≤ (J \ H).card := card_le_card (filter_subset _ _)
    have hPart := bareContacts_partition (G := G) (I := J) (H := H) v
    by_cases hJ6 : (J ∩ H).card = 6
    · by_cases h5 : 5 ≤ bareContacts G (J \ H) v
      · obtain ⟨P, hX, _⟩ := AllNineProbe.of_independent ctx hB hJ hJ11 hJ6 hvJ h5 hFloor
        exact Or.inr (Or.inr (Or.inl ⟨P, by rw [hX]; omega⟩))
      · obtain ⟨P, hX, _⟩ := AllNineProbe.of_independent ctx hB hJ hJ11 hJ6 hvJ hRet hFloor
        exact Or.inr (Or.inl ⟨P, by rw [hX]; omega⟩)
    · have hJ7 : (J ∩ H).card = 7 := by omega
      obtain ⟨P, hX, _⟩ := AllNineProbe.of_independent ctx hB hJ hJ11 hJ7 hvJ hRet hFloor
      exact Or.inr (Or.inr (Or.inr ⟨P, by rw [hX]; omega⟩))

#print axioms rank_twelve_all_nine_seven_spoke_incidence_probe
#print axioms rank_twelve_all_nine_six_spoke_incidence_probe
end Erdos151.Order67.RankTwelveCrossing
