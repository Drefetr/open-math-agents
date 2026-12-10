import Order67ThirteenHighTwelveNoEightThreePAMaximumOmitted

/-! The omitted exterior highs have no bare edge between them. -/
namespace Erdos151.Order67
open Finset SimpleGraph

open Classical in
theorem rank_twelve_three_p_a_omitted_exterior_no_bare_edge
    {G : SimpleGraph (Fin 67)} {U I : Finset (Fin 67)} {a x y : Fin 67}
    (hI : G.IsIndepSet I) (haTwo : bareContacts G U a = 2)
    (hO : (U \ I).card ≤ if a ∈ I then 2 else 1)
    (hx : x ∈ U \ I) (hy : y ∈ U \ I) : ¬ Bare G x y := by
  intro hxy
  by_cases haI : a ∈ I
  . let A := U.filter (Bare G a)
    let O := U \ I
    have hAsub : A ⊆ O := by
      intro z hz
      have hzU := (mem_filter.mp hz).1
      have haz := (mem_filter.mp hz).2
      have hzI : z ∉ I := by
        intro hzI
        exact (hI haI hzI haz.1.ne) haz.1
      exact mem_sdiff.mpr ⟨ hzU, hzI ⟩
    have hA2 : A.card = 2 := haTwo
    have hO2 : O.card ≤ 2 := by simpa [haI] using hO
    have hEq : A = O := eq_of_subset_of_card_le hAsub (by omega)
    change x ∈ O at hx
    change y ∈ O at hy
    have hax : Bare G a x := (mem_filter.mp (hEq.symm ▸ hx)).2
    have hay : Bare G a y := (mem_filter.mp (hEq.symm ▸ hy)).2
    exact hxy.2 ⟨ a, hax.1, hay.1 ⟩
  . have hO1 : (U \ I).card ≤ 1 := by simpa [haI] using hO
    have hPair : ({x,y} : Finset (Fin 67)) ⊆ U \ I := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      . exact hx
      . exact hy
    have hc := card_le_card hPair
    have hPair2 : ({x,y} : Finset (Fin 67)).card = 2 := by simp [hxy.1.ne]
    omega

#print axioms rank_twelve_three_p_a_omitted_exterior_no_bare_edge
end Erdos151.Order67
