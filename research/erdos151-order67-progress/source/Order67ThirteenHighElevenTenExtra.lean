import Order67ThirteenHighElevenTenFiveSuccessor

/-! A nonbare neighbour of a grade-ten high charges selected (9,7) highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x v : Fin 67}

theorem rank_eleven_ten_nonbare_neighbour_a_cost (ctx : ManyHigh.Context G H)
    (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hx : x ∈ H) (hb : bareDegree G x = 10) (hxv : G.Adj x v) (hn : ¬ Bare G x v) :
    let J := insert v (bareRow G x)
    4 * spokes G H x ≤ 10 + (if v ∈ H then 3 else 0) +
      ((J ∩ H).filter (fun y => bareDegree G y = 9 ∧ spokes G H y = 7)).card := by
  let A := bareRow G x
  let J := insert v A
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent x
  have hvA : v ∉ A := fun h => hn (mem_filter.mp h).2
  have hJ : G.IsIndepSet J := indep_insert_of_misses hA (fun y hy hvy =>
    (mem_filter.mp hy).2.2 ⟨v,hxv.symm,hvy⟩)
  have hSize : A.card = 10 := (TwelveHighUpper.bare_row_card x).trans hb
  have h11 : J.card = 11 := by rw [show J = insert v A from rfl,card_insert_of_notMem hvA,hSize]
  have hxJ : x ∉ J := by
    intro h
    rcases mem_insert.mp h with he | hy
    · exact hxv.ne he
    · exact (mem_filter.mp hy).2.1.ne rfl
  have hB := rank_eleven_maximum_a_contact_bound ctx hH hAlpha hJ h11 (mem_sdiff.mpr ⟨hx,hxJ⟩)
  have hs := (ManyHigh.bare_row_cut (G := G) (H := H) x).1
  change (A ∩ H).card + spokes G H x = bareDegree G x at hs
  have hPart := card_sdiff_add_card_inter A H
  have hR : A.card ≤ bareContacts G J x := card_le_card (fun y hy =>
    mem_filter.mpr ⟨mem_insert_of_mem hy,(mem_filter.mp hy).2⟩)
  have hL : (A \ H).card ≤ bareContacts G (J \ H) x := card_le_card (fun y hy =>
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_sdiff.mp hy).1,(mem_sdiff.mp hy).2⟩,
      (mem_filter.mp (mem_sdiff.mp hy).1).2⟩)
  change 4 * spokes G H x ≤ 10 + _ + ((J ∩ H).filter _).card
  by_cases hv : v ∈ H
  · have hEq : J ∩ H = insert v (A ∩ H) := by ext y; simp [J,hv,or_and_right]
    have hSub := card_insert_le v (A ∩ H)
    rw [hEq] at hB
    rw [if_pos hv,hEq]
    omega
  · have hEq : J ∩ H = A ∩ H := by ext y; simp [J,or_and_right,hv]
    rw [hEq] at hB
    rw [if_neg hv,hEq]
    omega

theorem rank_eleven_original_grade_ten_neighbours (hG : G.CliqueFree 4) (hCount : highCount G = 13)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13) (hAlpha : G.indepNum = 11) :
    let H := (univ : Finset (Fin 67)).filter (fun y => 6 ≤ bareDegree G y)
    ∀ x ∈ H, bareDegree G x = 10 →
      (spokes G H x = 5 → (∀ v, G.Adj x v → Bare G x v) ∧
        ((∃ y ∈ H, Bare G x y ∧ bareDegree G y = 10) ∨
          2 ≤ (H.filter (fun y => bareDegree G y = 9 ∧ spokes G H y = 7)).card)) ∧
      (∀ v, G.Adj x v → ¬ Bare G x v →
        4 * spokes G H x ≤ 10 + (if v ∈ H then 3 else 0) +
          (((insert v (bareRow G x)) ∩ H).filter (fun y => bareDegree G y = 9 ∧ spokes G H y = 7)).card) := by
  intro H x hx h10
  have hH : H.card = 13 := hCount
  have hLow (y : Fin 67) (hy : y ∉ H) : bareDegree G y ≤ 5 := by
    by_contra! hb
    exact hy (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (y : Fin 67) (_ : y ∈ H) : spokes G H y ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow y
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  exact ⟨fun h5 => ⟨fun _ hva => rank_eleven_grade_ten_four_low_or_five_pure ctx hH hAlpha hx h10
    (by omega) (Or.inr (by omega)) hva,rank_eleven_ten_five_has_ten_mate_or_two_a ctx hH hAlpha hx h10 h5⟩,
    fun _ hAdj hNot => rank_eleven_ten_nonbare_neighbour_a_cost ctx hH hAlpha hx h10 hAdj hNot⟩

#print axioms rank_eleven_ten_nonbare_neighbour_a_cost
#print axioms rank_eleven_original_grade_ten_neighbours
end Erdos151.Order67
