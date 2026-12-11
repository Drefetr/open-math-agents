import Order67ThirteenHighElevenOneStarCap
import Order67ThirteenHighElevenOneGradeEleven

/-! Contact bound for the small-spoke degree-eleven center. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_eleven_one_eight_small_center_contact_bound
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp3 : spokes G H p = 3)
    (hNoA : ∀ x ∈ H.filter (Bare G p),
      bareDegree G x ≠ 9 ∨ spokes G H x ≠ 7) :
    (∑ x ∈ H.filter (Bare G p),
      bareContacts G ((H \ insert p (isolates G H)) \ H.filter (Bare G p)) x) ≤
        2 * sevenDeficit G H (bareRow G p) ∧
      sevenDeficit G H (bareRow G p) ≤ 2 ∧
      4 + sevenDeficit G H (bareRow G p) ≤
        (∑ x ∈ H.filter (Bare G p),
          bareContacts G ((H \ insert p (isolates G H)) \ H.filter (Bare G p)) x) := by
  let U := isolates G H
  let S := H.filter (Bare G p)
  let X := H \ insert p U
  let W := X \ S
  obtain ⟨hpU, hSSub, hScard, hWcard, hSInd, hAdj⟩ :=
    rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  have hDelta := rank_eleven_one_eight_grade_eleven_row_deficit c hH hAlpha hOne hp hp11
  have hS : S = bareRow G p ∩ H := by
    ext x
    simp [S, bareRow, Bare, and_comm]
  have hDeficit : sevenDeficit G H (bareRow G p) ≤ 2 := by
    rw [hp3] at hDelta
    omega
  have hBudget : (∑ x ∈ S, (7 - spokes G H x)) =
      sevenDeficit G H (bareRow G p) := by
    rw [hS]
    rfl
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hSpokeCap (x : Fin 67) (hx : x ∈ S) : spokes G H x ≤ 7 := by
    obtain ⟨hxH, hxp⟩ := mem_filter.mp hx
    have hCap := c.spokesCap x hxH
    by_contra! h
    have hx8 : spokes G H x = 8 := by omega
    exact hIso x (mem_filter.mpr ⟨hxH, hx8⟩) p hp hxp.1.symm
  have hPoint (x : Fin 67) (hx : x ∈ S) :
      bareContacts G W x ≤ (if 7 - spokes G H x = 0 then 0 else 1 + (7 - spokes G H x)) := by
    have hxH : x ∈ H := (mem_filter.mp hx).1
    have hxS : x ∈ H.filter (Bare G p) := hx
    have hHigh := rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 hxS
    have hHighEq := rank_eleven_one_eight_star_bare_high_eq c hH hAlpha hOne hp hp11 hxS
    obtain ⟨hCut, hCutEq⟩ := (ManyHigh.bare_row_cut (G := G) (H := H) x)
    have hEquation :
        1 + bareContacts G W x + spokes G H x = bareDegree G x := by
      calc
        _ = bareContacts G H x + spokes G H x := by rw [hHighEq]
        _ = _ := by simpa [hCutEq] using hCut
    have hcCap := hSpokeCap x hx
    by_cases hd : 7 - spokes G H x = 0
    · have hc : spokes G H x = 7 := by omega
      have hnA := hNoA x hxS
      have hb : bareDegree G x ≤ 8 := by omega
      simp [hd]
      omega
    · have hb := hHigh
      simp [hd]
      omega
  have hEach (x : Fin 67) (hx : x ∈ S) :
      (if 7 - spokes G H x = 0 then 0 else 1 + (7 - spokes G H x)) ≤
        2 * (7 - spokes G H x) := by
    by_cases hd : 7 - spokes G H x = 0 <;> simp [hd] <;> omega
  have hSumPoint := sum_le_sum (s := S) hPoint
  have hSumEach := sum_le_sum (s := S) hEach
  have hBound :
      (∑ x ∈ S, bareContacts G W x) ≤
        2 * (∑ x ∈ S, (7 - spokes G H x)) := by
    have hScale :
        (∑ x ∈ S, (2 * (7 - spokes G H x))) =
          2 * (∑ x ∈ S, (7 - spokes G H x)) := by
      rw [← Finset.mul_sum]
    rw [hScale] at hSumEach
    exact hSumPoint.trans hSumEach
  rw [hBudget] at hBound
  have hI : G.IsIndepSet (bareRow G p) := TwelveHighUpper.bare_row_independent p
  have hIcard : (bareRow G p).card = 11 :=
    (TwelveHighUpper.bare_row_card p).trans hp11
  have hLocal : OrdinaryLocal G (bareRow G p) :=
    ordinary_local_of_maximum_independent hI (hIcard.trans hAlpha.symm)
  have hEff : 74 ≤ effective G (bareRow G p) :=
    effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hIcard
  have hpnot : p ∉ bareRow G p := by
    intro h
    exact (mem_filter.mp h).2.1.ne rfl
  have hpExt : p ∈ univ \ bareRow G p := mem_sdiff.mpr ⟨mem_univ p, hpnot⟩
  have hpContacts : bareContacts G (bareRow G p) p = 11 := by
    change (bareRow G p).card = 11
    exact hIcard
  have hEx := single_le_sum (s := univ \ bareRow G p)
    (f := fun y => bareContacts G (bareRow G p) y - 2)
    (fun _ _ => Nat.zero_le _) hpExt
  rw [hpContacts] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ bareRow G p, bareDegree G x) =
    effective G (bareRow G p) +
      ∑ y ∈ univ \ bareRow G p, (bareContacts G (bareRow G p) y - 2) at hRaw
  have hRawLower : 83 ≤ ∑ x ∈ bareRow G p, bareDegree G x := by omega
  have hLowCard : (bareRow G p \ H).card = 3 := by
    have hh := card_sdiff_add_card_inter (bareRow G p) H
    have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
    rw [hCut] at hh
    change _ + bareDegree G p = _ at hh
    rw [hp11, hp3] at hh
    omega
  have hLowRaw : (∑ x ∈ bareRow G p \ H, bareDegree G x) ≤ 15 := by
    have h := sum_le_sum (s := bareRow G p \ H) fun x hx =>
      c.lowGrade x (mem_sdiff.mp hx).2
    simpa [Nat.mul_comm, hLowCard] using h
  have hSCard : S.card = 8 := by omega
  have hSRow : bareRow G p ∩ H = S := by ext x; simp [S, bareRow, and_comm]
  have hSpokeSum : (∑ x ∈ S, spokes G H x) +
      (∑ x ∈ S, (7 - spokes G H x)) = 7 * S.card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ x ∈ S, (7 : Nat) := by
        apply sum_congr rfl
        intro x hx
        have hcap := hSpokeCap x hx
        omega
      _ = 7 * S.card := by rw [sum_const, smul_eq_mul]
  have hHighPoint (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x = spokes G H x + 1 + bareContacts G W x := by
    have hEq := rank_eleven_one_eight_star_bare_high_eq c hH hAlpha hOne hp hp11 hx
    obtain ⟨_, hCut⟩ := (ManyHigh.bare_row_cut (G := G) (H := H) x)
    rw [hCut] at hEq
    change bareDegree G x = _ + _ at hEq
    have hcap := hSpokeCap x hx
    omega
  have hHighRaw : (∑ x ∈ S, bareDegree G x) +
      sevenDeficit G H (bareRow G p) =
        64 + (∑ x ∈ S, bareContacts G W x) := by
    have hSumEq : (∑ x ∈ S, bareDegree G x) =
        (∑ x ∈ S, spokes G H x) + S.card + (∑ x ∈ S, bareContacts G W x) := by
      rw [← sum_add_distrib, ← sum_add_distrib]
      calc
        _ = ∑ x ∈ S, (spokes G H x + 1 + bareContacts G W x) := by
          apply sum_congr rfl
          intro x hx
          exact hHighPoint x hx
        _ = _ := by rw [sum_add_distrib, sum_const, smul_eq_mul]
    rw [hBudget] at hSpokeSum
    rw [hSumEq, hSCard] at *
    omega
  have hRawSplit := sum_sdiff (f := bareDegree G)
    (show bareRow G p ∩ H ⊆ bareRow G p from inter_subset_left)
  rw [sdiff_inter_self_left, hSRow] at hRawSplit
  have hRawUpper : (∑ x ∈ bareRow G p, bareDegree G x) ≤
      79 - sevenDeficit G H (bareRow G p) + (∑ x ∈ S, bareContacts G W x) := by
    have hCards := card_sdiff_add_card_inter (bareRow G p) H
    rw [hSCard] at hCards
    omega
  have hLower : 4 + sevenDeficit G H (bareRow G p) ≤
      (∑ x ∈ S, bareContacts G W x) := by omega
  exact ⟨hBound, hDeficit, hLower⟩

#print axioms rank_eleven_one_eight_small_center_contact_bound
end Erdos151.Order67
