import Order67ThirteenHighTwelveNoEightANoTwoGradeTenNeighbors

/-! Eleven A highs allow at most one grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_eleven_a_unique_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA11 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 11)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) : p = r := by
  by_contra hpr
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let Q := aHighsMeetingGradeTen G H
  let Np := A.filter (Bare G p)
  let Nr := A.filter (Bare G r)
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrNotA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  change A.card = 11 at hA11
  have hAsub : A ⊆ H := filter_subset _ _
  have hOut2 : (H \ A).card = 2 := by
    rw [card_sdiff_of_subset hAsub, hH, hA11]
  have hPairSub : ({p,r} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    . exact mem_sdiff.mpr ⟨hpH, hpNotA⟩
    . exact mem_sdiff.mpr ⟨hrH, hrNotA⟩
  have hPair2 : ({p,r} : Finset (Fin 67)).card = 2 := by simp [hpr]
  have hOut : H \ A = {p,r} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hr5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 hvH hv9 hv7).2
  have hpRow5 : (bareRow G p ∩ H).card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1; omega
  have hrRow5 : (bareRow G r ∩ H).card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) r).1; omega
  have hpRowSub : bareRow G p ∩ H ⊆ insert r Np := by
    intro x hx
    have hpx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . exact mem_insert_of_mem (mem_filter.mpr ⟨hxA, hpx⟩)
    . have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      rw [hOut] at hxOut
      simp only [mem_insert, mem_singleton] at hxOut
      rcases hxOut with hxp | hxr
      . exact False.elim (hpx.1.ne hxp.symm)
      . exact mem_insert.mpr (Or.inl hxr)
  have hrRowSub : bareRow G r ∩ H ⊆ insert p Nr := by
    intro x hx
    have hrx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    by_cases hxA : x ∈ A
    . exact mem_insert_of_mem (mem_filter.mpr ⟨hxA, hrx⟩)
    . have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      rw [hOut] at hxOut
      simp only [mem_insert, mem_singleton] at hxOut
      rcases hxOut with hxp | hxr
      . exact mem_insert.mpr (Or.inl hxp)
      . exact False.elim (hrx.1.ne hxr.symm)
  have hp4 : 4 ≤ Np.card := by have hc := card_le_card hpRowSub; have hi := card_insert_le r Np; omega
  have hr4 : 4 ≤ Nr.card := by have hc := card_le_card hrRowSub; have hi := card_insert_le p Nr; omega
  have hDisj : Disjoint Np Nr := by
    apply Finset.disjoint_left.mpr
    intro x hxp hxr
    have hxA := (mem_filter.mp hxp).1
    have hxH := (mem_filter.mp hxA).1
    have ht := (mem_filter.mp hxA).2
    exact rank_twelve_no_eight_a_no_two_grade_ten_neighbors c hH hAlpha hSpokes
      hpH hp10 hrH hr10 hpr hxH ht.1 ht.2 (hSym p x (mem_filter.mp hxp).2) (hSym r x (mem_filter.mp hxr).2)
  have hUnionSub : Np ∪ Nr ⊆ Q := by
    intro x hx
    rcases mem_union.mp hx with hx | hx
    . have hxA := (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨hxA, p, hpH, hp10, hSym p x (mem_filter.mp hx).2⟩
    . have hxA := (mem_filter.mp hx).1
      exact mem_filter.mpr ⟨hxA, r, hrH, hr10, hSym r x (mem_filter.mp hx).2⟩
  have hUnion := card_le_card hUnionSub
  rw [card_union_of_disjoint hDisj] at hUnion
  have hBudget := rank_twelve_no_eight_a_grade_ten_exclusive_budget c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7
  change 3 * A.card + 2 * Q.card ≤ 49 at hBudget
  change A.card = 11 at hA11
  by_cases hBare : Bare G p r
  . have hStronger := rank_twelve_no_eight_adjacent_grade_tens_exclusive_budget c hH hAlpha hSpokes
      hpH hp10 hrH hr10 hBare hvH hv9 hv7
    change 3 * A.card + 2 * Q.card ≤ 44 at hStronger
    omega
  . have hpAll : bareRow G p ∩ H ⊆ Np := by
      intro x hx
      have hpx := (mem_filter.mp (mem_inter.mp hx).1).2
      have hx' := hpRowSub hx
      rcases mem_insert.mp hx' with he | he
      . subst x; exact False.elim (hBare hpx)
      . exact he
    have hrAll : bareRow G r ∩ H ⊆ Nr := by
      intro x hx
      have hrx := (mem_filter.mp (mem_inter.mp hx).1).2
      have hx' := hrRowSub hx
      rcases mem_insert.mp hx' with he | he
      . subst x; exact False.elim (hBare (hSym r p hrx))
      . exact he
    have hp5A := card_le_card hpAll
    have hr5A := card_le_card hrAll
    omega

#print axioms rank_twelve_no_eight_eleven_a_unique_grade_ten
end Erdos151.Order67
