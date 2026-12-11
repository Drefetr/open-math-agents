import Order67ThirteenHighElevenZeroGradeEightFiberGeometry
import Order67MixedNonbareHolderSlots
import Order67PrivateGroups

/-! Weighted bound on ordinary private vertices in a grade-eight bare row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open AtMostFiveHigh (fiber fiber_contact fiber_private oneContact sum_fiber_sizes)

open Classical in
theorem ordinary_eight_private_weighted_of_fibers
    {G : SimpleGraph (Fin 67)} {H A : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hA8 : A.card = 8)
    (hPair : ∀ a ∈ A, ∀ x y, OrdinaryPrivateAt G A a x → OrdinaryPrivateAt G A a y →
      x ≠ y → (x ∉ H ∨ y ∉ H) → G.Adj x y)
    (hTriple : ∀ a ∈ A, ∀ T : Finset (Fin 67), T.card = 3 →
      (∀ x ∈ T, OrdinaryPrivateAt G A a x) → G.IsIndepSet T → False) :
    let E := (H \ A).filter (fun x => ¬ PureAt G x)
    5 * (oneContact G A (univ \ A)).card ≤ 80 + 3 * E.card := by
  intro E
  let L := lows H \ A
  let K := H \ A
  let P := fiber G A L
  let Q := fiber G A K
  let R := fun a => (Q a).filter fun x => ¬ Bare G x a
  have hOutP (a x : Fin 67) (hx : x ∈ P a) : x ∉ A :=
    (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hOutQ (a x : Fin 67) (hx : x ∈ Q a) : x ∉ A :=
    (mem_sdiff.mp (mem_filter.mp hx).1).2
  have hLow (a x : Fin 67) (hx : x ∈ P a) : x ∉ H :=
    (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
  have hSlot (a : Fin 67) (ha : a ∈ A) : 5 * ((P a).card + (Q a).card) ≤ 10 + 3 * (R a).card := by
    refine mixed_nonbare_holder_slots hG ?_ ?_ ?_
    · intro x hx y hy hxy
      exact hPair a ha x y (fiber_private hx (hOutP a x hx))
        (fiber_private hy (hOutP a y hy)) hxy (Or.inl (hLow a x hx))
    · intro x hx y hy
      have hxy : x ≠ y := fun h => hLow a y hy (h ▸ (mem_sdiff.mp (mem_filter.mp hx).1).1)
      exact hPair a ha x y (fiber_private hx (hOutQ a x hx))
        (fiber_private hy (hOutP a y hy)) hxy (Or.inr (hLow a y hy))
    · intro T hT hn hTI
      exact hTriple a ha T hn (fun x hx => fiber_private (hT hx) (hOutQ a x (hT hx))) hTI
  have hCover : oneContact G A (univ \ A) ⊆ oneContact G A L ∪ oneContact G A K := by
    intro x hx
    obtain ⟨hxOut,hxOne⟩ := mem_filter.mp hx
    obtain ⟨hxU,hxA⟩ := mem_sdiff.mp hxOut
    by_cases hxH : x ∈ H
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxH,hxA⟩,hxOne⟩)
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxU,hxH⟩,hxA⟩,hxOne⟩)
  have hc := (card_le_card hCover).trans (card_union_le _ _)
  rw [←sum_fiber_sizes G A L, ←sum_fiber_sizes G A K] at hc
  change _ ≤ (∑ a ∈ A, (P a).card) + (∑ a ∈ A, (Q a).card) at hc
  have hBad (a : Fin 67) (ha : a ∈ A) : R a ⊆ fiber G A E a := by
    intro x hx
    obtain ⟨hxQ,hxNot⟩ := mem_filter.mp hx
    obtain ⟨hxK,hxRow⟩ := mem_filter.mp hxQ
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨hxK,fun h => hxNot (h a (fiber_contact hxQ).2)⟩,hxRow⟩
  have hSum := sum_le_sum hSlot
  rw [sum_add_distrib,sum_const,smul_eq_mul,hA8,←mul_sum,←mul_sum,sum_add_distrib] at hSum
  have hBadSum := sum_le_sum (s := A) (fun a ha => card_le_card (hBad a ha))
  rw [sum_fiber_sizes] at hBadSum
  have hCap : (oneContact G A E).card ≤ E.card := card_le_card (filter_subset _ _)
  omega

open Classical in
theorem rank_eleven_grade_eight_private_weighted
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hAlpha : G.indepNum = 11)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 8)
    (hu8 : bareDegree G u = 8) (hu6 : 6 ≤ spokes G H u) :
    let A := bareRow G u
    let E := (H \ A).filter (fun x => ¬ PureAt G x)
    5 * (oneContact G A (univ \ A)).card ≤ 80 + 3 * E.card := by
  obtain ⟨_,hPair,hTriple⟩ := rank_eleven_grade_eight_fiber_geometry c hAlpha hGrade hu8 hu6
  exact ordinary_eight_private_weighted_of_fibers c.fourFree
    ((TwelveHighUpper.bare_row_card u).trans hu8) hPair hTriple

#print axioms ordinary_eight_private_weighted_of_fibers
#print axioms rank_eleven_grade_eight_private_weighted
end Erdos151.Order67
