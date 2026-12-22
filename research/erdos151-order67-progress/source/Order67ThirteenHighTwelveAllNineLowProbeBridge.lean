import Order67ThirteenHighTwelveAllNineLowUnion
import Order67ThirteenHighTwelveAllNineProbeIncidenceBound
import Order67ThirteenHighTwelveAllNineTightSupport

/-!
Draft graph-side companion to LowUnion.lean. At each genuine probe in the
all-nine case, charge the full high incidence of each retained low to the
omitted columns. The conclusion uses the deficit sum on selected highs.
When every high has six or seven spokes, that sum counts the selected T.
-/

namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem AllNineProbe.weighted_row_cost
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    {n s r F : ℕ} (P : AllNineProbe G H v n s r F)
    (hH : H.card = 13) (hB : ∀ x ∈ H, bareDegree G x = 9)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hv : v ∈ H) :
    let R := P.low.filter (Bare G v)
    (∑ l ∈ R, (bareContacts G H l - 1)) +
      (∑ x ∈ P.high, (7 - spokes G H x)) + r + F ≤ 26 + 5 * n := by
  intro R
  let O := H \ P.high
  have hO : O.card = 13 - s := by
    change (H \ P.high).card = 13 - s
    rw [card_sdiff_of_subset P.high_subset, hH, P.width_eq]
  have hs := card_le_card P.high_subset
  rw [P.width_eq, hH] at hs
  have hI : G.IsIndepSet P.high :=
    P.independent.mono (by intro x hx; exact Or.inl hx)
  have hDeg (x : Fin 67) (hx : x ∈ P.high) :
      bareContacts G H x = 2 + (7 - spokes G H x) := by
    have hcut := all_nine_bare_degree_cut hB (P.high_subset hx)
    have hsp := hSp x (P.high_subset hx)
    omega
  have hHigh : (∑ x ∈ O, bareContacts G P.high x) =
      2 * s + ∑ x ∈ P.high, (7 - spokes G H x) := by
    rw [show (∑ x ∈ O, bareContacts G P.high x) =
        ∑ x ∈ P.high, bareContacts G H x from sum_outside_contacts (H := H) hI,
        sum_congr rfl hDeg, sum_add_distrib, sum_const, smul_eq_mul, P.width_eq,
        Nat.mul_comm s 2]
  have hSub : R ⊆ P.low := filter_subset _ _
  have hR : r ≤ R.card := P.retained_le
  have hEach (l : Fin 67) (hl : l ∈ R) :
      (bareContacts G H l - 1) + 1 = bareContacts G O l := by
    have hvL : Bare G v l := (mem_filter.mp hl).2
    have hPos : 0 < bareContacts G H l :=
      card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, flipBare hvL⟩⟩
    have he : H.filter (Bare G l) = O.filter (Bare G l) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxH, hlx⟩ := mem_filter.mp hx
        have hn : x ∉ P.high := fun hxP =>
          P.independent (Or.inr (hSub hl)) (Or.inl hxP) hlx.1.ne hlx.1
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxH, hn⟩, hlx⟩
      · intro hx
        obtain ⟨hxO, hlx⟩ := mem_filter.mp hx
        exact mem_filter.mpr ⟨(mem_sdiff.mp hxO).1, hlx⟩
    have hec : bareContacts G H l = bareContacts G O l :=
      congrArg Finset.card he
    omega
  have hLow : (∑ l ∈ R, (bareContacts G H l - 1)) + r ≤
      ∑ x ∈ O, bareContacts G P.low x := by
    calc
      _ ≤ (∑ l ∈ R, (bareContacts G H l - 1)) + R.card :=
        Nat.add_le_add_left hR _
      _ = ∑ l ∈ R, ((bareContacts G H l - 1) + 1) := by
        rw [sum_add_distrib, sum_const, smul_eq_mul, mul_one]
      _ = ∑ l ∈ R, bareContacts G O l := sum_congr rfl hEach
      _ = ∑ x ∈ O, bareContacts G R x := sum_bareContacts_comm R O
      _ ≤ _ := sum_le_sum (fun _ _ => card_le_card (filter_subset_filter _ hSub))
  have hCap := sum_le_sum (s := O)
    (f := fun x => bareContacts G P.high x + bareContacts G P.low x)
    (g := fun x => (bareContacts G P.high x + bareContacts G P.low x - 2) + 2)
    (fun x _ => by omega)
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul, hO, hHigh] at hCap
  have hBudget : F + (∑ x ∈ O, (bareContacts G P.high x + bareContacts G P.low x - 2)) ≤
      5 * n + 4 * s := P.budget
  refine LowUnion.probe_score (s := s) ?_ hs
  omega

#print axioms AllNineProbe.weighted_row_cost

end Erdos151.Order67.RankTwelveCrossing
