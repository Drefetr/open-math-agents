import Order67ThirteenHighTwelveAllNineProbeIncidenceBound

/-! A seven-spoke probe with two selected spoke deficits supplies five exclusive lows. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (exclusiveLows)

open Classical in
theorem rank_twelve_all_nine_probe_deficit_two_exclusive
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (hH : H.card = 13) (hSp : ∀ x ∈ H, spokes G H x ≤ 7)
    (hB : ∀ x ∈ H, bareDegree G x = 9) (hvH : v ∈ H)
    (P : AllNineProbe G H v 11 6 5 74)
    (hDef : (∑ x ∈ P.high, (7 - spokes G H x)) = 2)
    (hCols : ∀ x ∈ H \ P.high, bareContacts G P.high x ≤ 2) :
    ∃ R ⊆ lows H, R ⊆ exclusiveLows G H v ∧ 5 ≤ R.card := by
  let O := H \ P.high
  have hO : O.card = 7 := by change (H \ P.high).card = 7; rw [card_sdiff_of_subset P.high_subset, hH, P.width_eq]
  have hHigh (x : Fin 67) (hx : x ∈ P.high) : bareContacts G H x = 2 + (7 - spokes G H x) := by
    have h := all_nine_bare_degree_cut hB (P.high_subset hx)
    have hs := hSp x (P.high_subset hx)
    omega
  have hI : G.IsIndepSet P.high := P.independent.mono (by intro x hx; exact Or.inl hx)
  have hSum : (∑ x ∈ O, bareContacts G P.high x) = 14 := by
    rw [sum_outside_contacts (H := H) hI,
      show (∑ x ∈ P.high, bareContacts G H x) = ∑ x ∈ P.high, (2 + (7 - spokes G H x)) from sum_congr rfl hHigh,
      sum_add_distrib, sum_const, smul_eq_mul, P.width_eq, hDef]
  have hBalance := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) P.high O
  have hZero : (∑ x ∈ O, (bareContacts G P.high x - 2)) = 0 := sum_eq_zero fun x hx => by
    have h := hCols x hx
    omega
  rw [hO, hSum, hZero] at hBalance
  have hExact (x : Fin 67) (hx : x ∈ O) : bareContacts G P.high x = 2 := by
    have hc := hCols x hx
    have hg := single_le_sum (s := O) (f := fun x => 2 - bareContacts G P.high x)
      (fun _ _ => Nat.zero_le _) hx
    omega
  let C := O.filter (fun q => q ≠ v ∧ ¬ Bare G v q)
  let R := P.low.filter (Bare G v)
  have hvO : v ∈ O := mem_sdiff.mpr ⟨hvH, P.omitted⟩
  let E (q : Fin 67) := bareContacts G P.high q + (if q = v then 5 else 0) - 2
  have hE : 5 ≤ ∑ q ∈ O, E q := by
    have h := single_le_sum (s := O) (f := E) (fun _ _ => Nat.zero_le _) hvO
    simpa [E, hExact v hvO] using h
  have hC : (∑ q ∈ C, (2 - bareContacts G P.high q)) = 0 := sum_eq_zero fun q hq => by
    rw [hExact q (mem_filter.mp hq).1]; decide
  have hBudget := P.retained_offcenter_incidence_bound (Subset.rfl : H ⊆ H) hvH
  change (∑ l ∈ R, (bareContacts G H l - 1)) + (∑ q ∈ O, E q) + 74 ≤
    5 * 11 + 4 * 6 + ∑ q ∈ C, (2 - bareContacts G P.high q) at hBudget
  rw [hC] at hBudget
  have hOne (l : Fin 67) (hl : l ∈ R) : bareContacts G H l ≤ 1 := by
    have hh := single_le_sum (s := R) (f := fun l => bareContacts G H l - 1)
      (fun _ _ => Nat.zero_le _) hl
    omega
  refine ⟨R, (filter_subset _ _).trans P.low_subset, ?_, P.retained_le⟩
  intro l hl
  obtain ⟨hlP,hvl⟩ := mem_filter.mp hl
  refine mem_filter.mpr ⟨P.low_subset hlP,hvl,?_⟩
  intro q hq hql
  by_contra hn
  have hs : ({q,v} : Finset _) ⊆ H.filter (Bare G l) := insert_subset
    (mem_filter.mpr ⟨hq, flipBare hql⟩) (singleton_subset_iff.mpr (mem_filter.mpr ⟨hvH, flipBare hvl⟩))
  have hh := card_le_card hs
  rw [card_pair hn] at hh
  have hc := hOne l hl
  change 2 ≤ bareContacts G H l at hh
  omega

#print axioms rank_twelve_all_nine_probe_deficit_two_exclusive
end Erdos151.Order67.RankTwelveCrossing
