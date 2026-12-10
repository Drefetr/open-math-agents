import Order67ThirteenHighTwelveElevenThreeSecondHub

/-! Saturation of a local (10,6) row with one grade-eleven high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_card bare_row_independent)

open Classical in
/-- In a local (10,6) bare row containing one grade-eleven high, if all other
selected highs have grade at most ten, they all have grade exactly ten. -/
theorem rank_twelve_local_ten_six_unique_eleven_other_highs_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {q r : Fin 67}
    (c : ManyHigh.Context G H) (hqH : q ∈ H) (hq10 : bareDegree G q = 10)
    (hq6 : spokes G H q = 6) (hrH : r ∈ H) (hqr : Bare G q r)
    (hr11 : bareDegree G r = 11) (hLocal : OrdinaryLocal G (bareRow G q))
    (hCap : ∀ x ∈ (bareRow G q ∩ H).erase r, bareDegree G x ≤ 10) :
    ∀ x ∈ (bareRow G q ∩ H).erase r, bareDegree G x = 10 := by
  let B := bareRow G q
  let S := B ∩ H
  let T := S.erase r
  have hB : G.IsIndepSet B := bare_row_independent q
  have hB10 : B.card = 10 := (bare_row_card q).trans hq10
  have hqB : q ∉ B := fun h => (mem_filter.mp h).2.1.ne rfl
  have hrB : r ∈ B := mem_filter.mpr ⟨mem_univ _, hqr⟩
  have hrS : r ∈ S := mem_inter.mpr ⟨hrB, hrH⟩
  have hS4 : S.card = 4 := by
    have hc := (bare_row_cut (G := G) (H := H) q).1
    change S.card + spokes G H q = bareDegree G q at hc
    omega
  have hT3 : T.card = 3 := by change (S.erase r).card = 3; rw [card_erase_of_mem hrS, hS4]
  have hAll : bareContacts G B q = 10 := by
    change (B.filter (Bare G q)).card = 10
    have he : B.filter (Bare G q) = B := filter_eq_self.mpr (fun x hx => (mem_filter.mp hx).2)
    rw [he, hB10]
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hLow := sum_le_sum (s := B \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show B ∩ H ⊆ B from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ B \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hPart
  have hSplit := sum_erase_add S (fun x => bareDegree G x) hrS
  change (∑ x ∈ T, bareDegree G x) + bareDegree G r = _ at hSplit
  rw [hr11] at hSplit
  have hEx := single_le_sum (s := univ \ B) (f := fun x => bareContacts G B x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hqB⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hB
  change (∑ x ∈ B, bareDegree G x) = effective G B + _ at hRaw
  have hUpper := sum_le_sum hCap
  change (∑ x ∈ T, bareDegree G x) ≤ ∑ _x ∈ T, (10 : ℕ) at hUpper
  have hEq : (∑ x ∈ T, bareDegree G x) = ∑ _x ∈ T, (10 : ℕ) := by
    simp [hT3] at hUpper ⊢
    omega
  exact (sum_eq_sum_iff_of_le hCap).1 hEq

open Classical in
/-- A grade-ten high bare to an (11,3) hub and one endpoint of a bare edge
to an external high has six low spokes. -/
theorem rank_twelve_eleven_three_grade_ten_shared_bare_edge_spokes_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x w r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hxH : x ∈ H) (hux : Bare G u x) (hx10 : bareDegree G x = 10)
    (hrH : r ∈ H) (hrB : r ∉ bareRow G u) (hwx : Bare G w x) (hwr : Bare G w r) :
    spokes G H x = 6 := by
  let B := bareRow G u
  have hB : G.IsIndepSet B := bare_row_independent u
  have hxB : x ∈ B := mem_filter.mpr ⟨mem_univ _, hux⟩
  have hWidth : (B ∩ H).card = 8 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change (B ∩ H).card + spokes G H u = bareDegree G u at hc
    omega
  have hOutside : (H \ B).card = 5 := by
    have hc := card_sdiff_add_card_inter H B
    rw [inter_comm H B, hWidth, hH] at hc
    omega
  have hxr : ¬ Bare G x r := by
    intro hxr
    exact hwr.2 ⟨x, hwx.1.symm, hxr.1⟩
  have hSub : H.filter (Bare G x) ⊆ (H \ B).erase r := by
    intro y hy
    have hyH := (mem_filter.mp hy).1
    have hxy := (mem_filter.mp hy).2
    have hyB : y ∉ B := fun hyB => hB hxB hyB hxy.1.ne hxy.1
    have hyr : y ≠ r := fun he => hxr (he ▸ hxy)
    exact mem_erase.mpr ⟨hyr, mem_sdiff.mpr ⟨hyH, hyB⟩⟩
  have hrOut : r ∈ H \ B := mem_sdiff.mpr ⟨hrH, hrB⟩
  have hHigh := card_le_card hSub
  change bareContacts G H x ≤ ((H \ B).erase r).card at hHigh
  rw [card_erase_of_mem hrOut, hOutside] at hHigh
  have hCut := (bare_row_cut (G := G) (H := H) x).1
  have hCut2 := (bare_row_cut (G := G) (H := H) x).2
  change (bareRow G x ∩ H).card + spokes G H x = bareDegree G x at hCut
  change (bareRow G x ∩ H).card = bareContacts G H x at hCut2
  have hs6 := rank_twelve_grade_ten_spokes_le_six c hH hAlpha hSpokes hxH hx10
  omega

#print axioms rank_twelve_eleven_three_grade_ten_shared_bare_edge_spokes_six
#print axioms rank_twelve_local_ten_six_unique_eleven_other_highs_ten
end Erdos151.Order67
