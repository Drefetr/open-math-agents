import Order67ThirteenHighTenGradeEightFiveHighExtraLuna
import Order67ThirteenHighTenLowSixPrivateTotalLuna
import Order67ThirteenHighTenJointExtras

/-! The second pointwise inequality and its local-ten consequence under a grade-eight ceiling. -/
namespace Erdos151.Order67.RankTenLowDegreeLuna
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open AtMostFiveHigh (ordinaryContacts)
open RankTenJoint (purity)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

theorem grade_eight_spokes_le_five_of_actual_caps (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hLo : ∀ y ∈ H, 6 ≤ bareDegree G y) (hHi : ∀ y ∈ H, bareDegree G y ≤ 8)
    {x : Fin 67} (hx : x ∈ H) (hb : bareDegree G x = 8) : spokes G H x ≤ 5 := by
  have hInit := actual_initial_profile ctx hH hAlpha hLo hHi
  have hDegree (v : Fin 67) (hv : v ∈ H) (h8 : bareDegree G v = 8) :=
    grade_eight_ordinary_degree_le_ten ctx hH hAlpha (fun z hz => (by decide : 5 ≤ 6).trans (hLo z hz)) hInit hv h8
  have h6 := initial_grade_spoke_bounds ctx hH hAlpha hHi hx
  have hn : spokes G H x ≠ 6 := fun he => no_high_grade_eight_six ctx hH hAlpha hLo hHi hDegree hx hb he
  exact Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h6 hn)

theorem actual_second_vertex_row (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hLo : ∀ y ∈ H, 6 ≤ bareDegree G y) (hHi : ∀ y ∈ H, bareDegree G y ≤ 8)
    (x : Fin 67) (hx : x ∈ H) :
    5*bareDegree G x + 2*spokes G H x + ordinaryContacts G (lows H) x ≤ 54 + purity G x := by
  have h86 (z : Fin 67) (hz : z ∈ H) (hb : bareDegree G z = 8) :=
    grade_eight_spokes_le_five_of_actual_caps ctx hH hAlpha hLo hHi hz hb
  apply second_row (actual_initial_profile ctx hH hAlpha hLo hHi x hx) (h86 x hx)
  intro hb hc
  have hTab := initial_extra_low_table ctx hH hAlpha hHi hx (hLo x hx)
  have he := (hTab.2.2.2.1 ⟨hb,hc⟩).1
  exact grade_eight_five_pure ctx hH hAlpha ctx.lowGrade (fun y hy => ⟨hLo y hy,hHi y hy⟩)
    h86 hx hb hc (card_eq_zero.mp he)

theorem no_seven_bare_contacts_into_ten (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hLo : ∀ y ∈ H, 6 ≤ bareDegree G y) (hHi : ∀ y ∈ H, bareDegree G y ≤ 8)
    (hI : G.IsIndepSet I) (hn : I.card = 10) {x : Fin 67} (hx : x ∈ H \ I) :
    bareContacts G I x ≤ 6 := by
  by_contra! hh
  apply ten_root_seven_impossible ctx hH hAlpha (fun y hy => (by decide : 5 ≤ 6).trans (hLo y hy))
    (fun y hy => initial_grade_spoke_bounds ctx hH hAlpha hHi (mem_inter.mp hy).2) ?_
    (fun y hy => actual_second_vertex_row ctx hH hAlpha hLo hHi y (mem_inter.mp hy).2)
    hI (ordinary_local_of_maximum_independent hI (hn.trans hAlpha.symm)) hn hx hh
  intro y hy
  have hInit := actual_initial_profile ctx hH hAlpha hLo hHi y (mem_inter.mp hy).2
  unfold Initial at hInit
  omega

#print axioms grade_eight_spokes_le_five_of_actual_caps
#print axioms actual_second_vertex_row
#print axioms no_seven_bare_contacts_into_ten

theorem grade_seven_ordinary_degree_le_twelve (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 10) (hLo : ∀ y ∈ H, 6 ≤ bareDegree G y) (hHi : ∀ y ∈ H, bareDegree G y ≤ 8)
    {x : Fin 67} (hx : x ∈ H) (hb : bareDegree G x = 7) : G.degree x ≤ 12 := by
  let A := ManyHigh.bareRow G x
  let E := G.neighborFinset x \ A
  have hA : A.card = 7 := (TwelveHighUpper.bare_row_card x).trans hb
  have hSub : A ⊆ G.neighborFinset x := fun y hy => (G.mem_neighborFinset x y).mpr (mem_filter.mp hy).2.1
  have hTri : G.CliqueFreeOn (E : Set (Fin 67)) 3 := by
    intro R hRE hC
    exact ctx.fourFree _ (hC.insert (a := x) (fun y hy =>
      (G.mem_neighborFinset x y).mp (mem_sdiff.mp (hRE hy)).1))
  have hSmall := triangleFree_independentTwo_card_le_five hTri (by
    intro T hTE hInd
    by_contra! hBig
    obtain ⟨R,hRT,hR3⟩ := exists_subset_card_eq (by omega : 3 ≤ T.card)
    have hRE := hRT.trans hTE
    have hExtras (y : Fin 67) (hy : y ∈ R) : G.Adj x y ∧ ¬ Bare G x y := by
      obtain ⟨hyN,hyA⟩ := mem_sdiff.mp (hRE hy)
      exact ⟨(G.mem_neighborFinset x y).mp hyN,fun he => hyA (mem_filter.mpr ⟨mem_univ _,he⟩)⟩
    have ⟨hJ,hDis⟩ := RankTenJoint.independent_bare_row_with_extras
      (hInd.mono (coe_subset.mpr hRT)) hExtras
    have hn : (A ∪ R).card = 10 := by rw [card_union_of_disjoint hDis,hA,hR3]
    have hxOut : x ∈ H \ (A ∪ R) := mem_sdiff.mpr ⟨hx,fun hm => by
      rcases mem_union.mp hm with hh | hh
      · exact G.irrefl (mem_filter.mp hh).2.1
      · exact G.irrefl (hExtras x hh).1⟩
    have hKeep : A.card ≤ bareContacts G (A ∪ R) x := card_le_card (fun y hy =>
      mem_filter.mpr ⟨mem_union_left _ hy,(mem_filter.mp hy).2⟩)
    have hh := no_seven_bare_contacts_into_ten ctx hH hAlpha hLo hHi hJ hn hxOut
    change bareContacts G (A ∪ R) x ≤ 6 at hh
    omega)
  have he := card_sdiff_add_card_eq_card hSub
  change E.card + A.card = (G.neighborFinset x).card at he
  rw [G.card_neighborFinset_eq_degree] at he
  omega

#print axioms grade_seven_ordinary_degree_le_twelve
end Erdos151.Order67.RankTenLowDegreeLuna
