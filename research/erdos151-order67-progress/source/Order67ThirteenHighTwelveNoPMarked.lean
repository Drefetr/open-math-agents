import Order67ThirteenHighTwelveNoEightTenNeighborClique
import Order67PEmptyMarkedUBudget

/-! The empty-family crossing budget at independence twelve. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective lows)
open ManyHigh (bareRow bare_row_cut spokeDeficit)
open TwelveHighUpper (eightTenHighs bare_row_card bare_row_independent)

open Classical in
theorem rank_twelve_no_p_high_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hx : x ∈ H) :
    bareDegree G x ≤ 9 + (8 - spokes G H x) := by
  have hEq : ({x} ∩ H : Finset (Fin 67)) = {x} :=
    inter_eq_left.mpr (singleton_subset_iff.mpr hx)
  have h := rank_twelve_no_eight_ten_raw_cap (I := {x}) ctx hH hAlpha hP
  simpa [spokeDeficit,hEq] using h

open Classical in
theorem rank_twelve_no_p_eight_spoke_high_contact_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hx : x ∈ H) (hx8 : spokes G H x = 8) :
    bareContacts G H x ≤ 1 := by
  have hCap := rank_twelve_no_p_high_grade_cap ctx hH hAlpha hP hx
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) x
  omega

open Classical in
theorem rank_twelve_no_p_marked_crossing_budget
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v : Fin 67} {floor : ℕ}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hI : G.IsIndepSet I)
    (hvH : v ∈ H) (hvI : v ∉ I) (hFloor : floor ≤ effective G I) :
    let U := H.filter fun y => spokes G H y = 8
    let δ := ∑ x ∈ I ∩ H, (7 - spokes G H x)
    floor + U.card + bareContacts G (I \ H) v + δ + bareRemainingExcess G H I v +
      (∑ y ∈ (H \ I).erase v, (2 - bareContacts G (I ∩ H) y - (if y ∈ U then 1 else 0))) ≤
      5 * I.card + 26 + (if spokes G H v = 8 then 1 else 0) + 2 * (I ∩ U).card :=
  ThirteenHighThirteen.marked_budget_with_eight_spoke_shortages hH ctx.lowGrade ctx.spokesCap
    (fun _ hx hc => rank_twelve_no_p_eight_spoke_high_contact_cap ctx hH hAlpha hP hx hc)
    hI hvH hvI hFloor

#print axioms rank_twelve_no_p_marked_crossing_budget

open Classical in
theorem rank_twelve_no_p_degree_twelve_spokes_le_four
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (hvH : v ∈ H) (hv12 : bareDegree G v = 12) :
    spokes G H v ≤ 4 := by
  have hFive := rank_twelve_eight_degree_twelve_spokes_le_five ctx hH hAlpha hvH hv12
  by_contra h
  have hv5 : spokes G H v = 5 := by omega
  let I := bareRow G v
  have hI : G.IsIndepSet I := bare_row_independent v
  have hI12 : I.card = 12 := (bare_row_card v).trans hv12
  have hvI : v ∉ I := fun h => (mem_filter.mp h).2.1.ne rfl
  obtain ⟨hAdd,hEq⟩ := bare_row_cut (G := G) (H := H) v
  have hI7 : (I ∩ H).card = 7 := by
    change (I ∩ H).card + spokes G H v = bareDegree G v at hAdd
    omega
  have hRow (I' : Finset (Fin 67)) (hsub : I' ⊆ I) : I'.filter (Bare G v) = I' :=
    filter_eq_self.mpr fun w hw => (mem_filter.mp (hsub hw)).2
  have hRet : bareContacts G (I \ H) v = 5 := by
    change ((I \ H).filter (Bare G v)).card = 5
    rw [hRow _ sdiff_subset]
    have h := card_sdiff_add_card_inter I H
    omega
  have hTot : bareContacts G I v = 12 := by
    change (I.filter (Bare G v)).card = 12
    rw [hRow _ (Subset.refl _),hI12]
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve ctx.fourFree ctx.no14 hI
    (ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)) hI12
  have hMark := ctx.marked_budget hI (mem_sdiff.mpr ⟨hvH,hvI⟩)
  rw [hH,hRet,hI12,hI7] at hMark
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hvI⟩)
  have hCap := rank_twelve_no_eight_ten_raw_cap (I := I) ctx hH hAlpha hP
  omega

#print axioms rank_twelve_no_p_degree_twelve_spokes_le_four
end Erdos151.Order67
