import Order67EightHighNineGrades
import Order67ElevenHighThirteenAfterNine
import Order67TenHighNineLowDegree

/-! Ordinary degree costs at maximum nine-sets, independently of the high count. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- An ordinary nonbare link at bare degree seven has at most five vertices. -/
theorem nine_degree_le_twelve_of_bare_seven (hG : G.CliqueFree 4)
    (hAlpha : G.indepNum = 9) {u : Fin 67} (hu7 : bareDegree G u = 7) :
    G.degree u ≤ 12 := by
  let B := (univ : Finset (Fin 67)).filter (Bare G u)
  let N := G.neighborFinset u
  let E := N \ B
  have hB7 : B.card = 7 := hu7
  have hBN : B ⊆ N := fun x hx => (G.mem_neighborFinset u x).mpr (mem_filter.mp hx).2.1
  have hExtra (x : Fin 67) (hx : x ∈ E) : G.Adj u x ∧ ¬ Bare G u x :=
    ⟨(G.mem_neighborFinset u x).mp (mem_sdiff.mp hx).1, fun hb =>
      (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ x, hb⟩)⟩
  have hTri : G.CliqueFreeOn (E : Set (Fin 67)) 3 := by
    intro T hTE hTC
    exact hG _ (hTC.insert (a := u) fun x hx => (hExtra x (hTE hx)).1)
  have hE5 : E.card ≤ 5 := by
    apply triangleFree_independentTwo_card_le_five hTri
    intro T hTE hT
    by_contra! hMany
    obtain ⟨R, hRT, hR3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
    have hRE := hRT.trans hTE
    have hDis : Disjoint B R := disjoint_left.mpr fun x hxB hxR =>
      (hExtra x (hRE hxR)).2 (mem_filter.mp hxB).2
    have hInd := TenHighThirteen.bare_neighborhood_union_extra_independent
      (fun x hx => hExtra x (hRE hx)) (hT.mono (coe_subset.mpr hRT))
    have hCap := hInd.card_le_indepNum
    change (B ∪ R).card ≤ G.indepNum at hCap
    rw [card_union_of_disjoint hDis, hB7, hR3, hAlpha] at hCap
    omega
  have hSplit := card_sdiff_add_card_eq_card hBN
  change E.card + B.card = (G.neighborFinset u).card at hSplit
  rw [G.card_neighborFinset_eq_degree, hB7] at hSplit
  omega

open Classical in
/-- Twice the bare degree is bounded by thirteen plus the ordinary cost
of an anchor at independence nine. -/
theorem nine_bare_degree_le_ordinary_cost (hG : G.CliqueFree 4)
    (hAlpha : G.indepNum = 9) (v : Fin 67) :
    2 * bareDegree G v ≤
      13 + (13 - G.degree v) + if bareDegree G v = 9 then 1 else 0 := by
  have hGrade := (bare_degree_le_independence_number G v).trans_eq hAlpha
  by_cases hSmall : bareDegree G v ≤ 6
  · omega
  have hCases : bareDegree G v = 7 ∨ bareDegree G v = 8 ∨ bareDegree G v = 9 := by omega
  rcases hCases with h7 | h8 | h9
  · have hDegree := nine_degree_le_twelve_of_bare_seven hG hAlpha h7
    simp [h7]
    omega
  · have hDegree := independence_nine_grade_eight_degree_le_ten hG hAlpha h8
    simp [h8]
    omega
  · have hDegree := pure_vertex_degree_eq_bare_degree (independence_nine_grade_nine_pure hAlpha h9)
    simp [hDegree, h9]

open Classical in
/-- At independence nine, a marked omitted vertex receives at most three
more bare contacts than the number of selected highs. -/
theorem nine_retained_bare_contacts_le_high_width_add_three
    (hG : G.CliqueFree 4) (hNo14 : ∀ T, Safe G T → T.card ≤ 13)
    (hAlpha : G.indepNum = 9) (hLowGrade : ∀ v ∉ H, bareDegree G v ≤ 5)
    {I : Finset (Fin 67)} {u : Fin 67} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (huI : u ∉ I) : bareContacts G I u ≤ (I ∩ H).card + 3 := by
  let S := I ∩ H
  let P := I.filter fun v => bareDegree G v = 9
  let D := fun v => 13 - G.degree v
  have hDegree (v : Fin 67) : G.degree v ≤ 13 := by
    simpa using hNo14 (G.neighborFinset v)
      (Erdos151.Pack_Clique151Pivot_good_neighborhood G hG v)
  have hLocal := ordinary_local_of_maximum_independent hI (hI9.trans hAlpha.symm)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine hG hNo14 hI hLocal hI9
  have hOrd := ordinary_local_deficit_private_excess_bound (P := P) hG hI hLocal
    (filter_subset _ _)
    (fun v hv => independence_nine_grade_nine_pure hAlpha (mem_filter.mp hv).2)
    (fun v _ => hDegree v)
  change 2 * 67 + (∑ v ∈ I, D v) + P.card + _ ≤ 17 * I.card at hOrd
  have hCost := sum_le_sum (s := S) (fun v _ => nine_bare_degree_le_ordinary_cost hG hAlpha v)
  change (∑ v ∈ S, 2 * bareDegree G v) ≤
    ∑ v ∈ S, (13 + D v + if bareDegree G v = 9 then 1 else 0) at hCost
  simp only [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← sum_filter, mul_one] at hCost
  have hD := sum_le_sum_of_subset_of_nonneg (f := D)
    (show S ⊆ I from inter_subset_left) (fun _ _ _ => Nat.zero_le _)
  have hP := card_le_card (show S.filter (fun v => bareDegree G v = 9) ⊆ P from
    filter_subset_filter _ inter_subset_left)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ I from inter_subset_left)
  rw [show I \ S = I \ H from sdiff_inter_self_left I H] at hSplit
  have hLow := sum_le_sum (s := I \ H) (g := fun _ => 5)
    (fun v hv => hLowGrade v (mem_sdiff.mp hv).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hExcess := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huI⟩)
  change bareContacts G I u ≤ S.card + 3
  omega

#print axioms nine_degree_le_twelve_of_bare_seven
#print axioms nine_retained_bare_contacts_le_high_width_add_three

end Erdos151.Order67.ElevenHighThirteen
