import Order67ElevenHighTenEightExit
import Order67ElevenHighTenInitial
import Order67TenHighNineLowDegree

/-! The seven-spoke cap and the ordinary degree bound used in low-fiber counting. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem ten_eight_spokes_bare_isolated (c : Context G H)
    (hAlpha : G.indepNum = 10) :
    ∀ v ∈ H, spokes G H v = 8 → ∀ w ∈ H, ¬ Bare G v w := by
  intro v _ hv8 w hw hvw
  have h := c.ten_eight_spoke_neighbors_are_low_spokes hAlpha hv8 hvw.1
  exact (mem_sdiff.mp (mem_filter.mp h).1).2 hw

theorem Context.ten_spokes_at_most_seven (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu : u ∈ H) : spokes G H u ≤ 7 :=
  c.ten_spokes_le_seven_of_eight_bounds hAlpha
    (fun v _ => c.ten_spokes_at_most_eight hAlpha v)
    (fun _ _ h10 => c.ten_grade_ten_spokes_at_most_five hAlpha h10)
    (fun _ _ h8 => c.ten_eight_spoke_grade hAlpha h8)
    (ten_eight_spokes_bare_isolated c hAlpha) hu

theorem Context.ten_seven_spoke_grade_le_eight (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7) : bareDegree G u ≤ 8 :=
  c.ten_seven_spoke_grade_le_eight_of_eight_bounds hAlpha
    (fun v _ => c.ten_spokes_at_most_eight hAlpha v)
    (fun _ _ h10 => c.ten_grade_ten_spokes_at_most_five hAlpha h10)
    (fun _ _ h8 => c.ten_eight_spoke_grade hAlpha h8) hu hu7

theorem Context.ten_grade_add_spokes_le_fifteen (c : Context G H) (hAlpha : G.indepNum = 10)
    {u : Fin 67} (hu : u ∈ H) : bareDegree G u + spokes G H u ≤ 15 := by
  have hGrade := bare_degree_le_independence_number G u
  have hC := c.ten_spokes_at_most_seven hAlpha hu
  by_cases h10 : bareDegree G u = 10
  · have := c.ten_grade_ten_spokes_at_most_five hAlpha h10
    omega
  by_cases h7 : spokes G H u = 7
  · have := c.ten_seven_spoke_grade_le_eight hAlpha hu h7
    omega
  omega

open Classical in
theorem Context.ten_ordinary_degree_le_eleven_of_grade_ge_nine (c : Context G H)
    (hAlpha : G.indepNum = 10) {u : Fin 67} (hGrade : 9 ≤ bareDegree G u) :
    G.degree u ≤ 11 := by
  have hTop := bare_degree_le_independence_number G u
  by_cases hu10 : bareDegree G u = 10
  · have hDegree := c.ten_grade_ten_ordinary_degree hAlpha hu10
    omega
  have hu9 : bareDegree G u = 9 := by omega
  let B := univ.filter (Bare G u)
  let E := G.neighborFinset u \ B
  have hB9 : B.card = 9 := hu9
  have hBN : B ⊆ G.neighborFinset u := by
    intro v hv
    simpa only [mem_neighborFinset] using (mem_filter.mp hv).2.1
  have hE : G.IsClique (E : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hNo
    let T : Finset (Fin 67) := {x, y}
    have hSingle : G.IsIndepSet ({y} : Finset (Fin 67)) := by simp
    have hT : G.IsIndepSet T := indep_insert_of_misses hSingle (by
      intro v hv
      rw [mem_singleton.mp hv]
      exact hNo)
    have hAt (v : Fin 67) (hv : v ∈ T) : v ∈ E := by
      rcases mem_insert.mp hv with rfl | hh
      · exact hx
      · exact (mem_singleton.mp hh).symm ▸ hy
    have hExtra (v : Fin 67) (hv : v ∈ T) : G.Adj u v ∧ ¬ Bare G u v := by
      obtain ⟨hvN, hvB⟩ := mem_sdiff.mp (hAt v hv)
      exact ⟨by simpa only [mem_neighborFinset] using hvN, fun h =>
        hvB (mem_filter.mpr ⟨mem_univ v, h⟩)⟩
    have hUnion : G.IsIndepSet (B ∪ T : Finset (Fin 67)) :=
      TenHighThirteen.bare_neighborhood_union_extra_independent hExtra hT
    have hDis : Disjoint B T := disjoint_left.mpr
      fun v hvB hvT => (mem_sdiff.mp (hAt v hvT)).2 hvB
    have hSize : (B ∪ T).card = 11 := by
      rw [card_union_of_disjoint hDis, hB9]
      simp [T, hxy]
    have hBound := hUnion.card_le_indepNum
    omega
  have hE2 : E.card ≤ 2 := by
    by_contra! hLarge
    obtain ⟨T, hTE, hT3⟩ := exists_subset_card_eq (show 3 ≤ E.card by omega)
    have hClique : G.IsNClique 3 T := ⟨hE.subset (coe_subset.mpr hTE), hT3⟩
    exact c.fourFree _ (hClique.insert (a := u) (fun v hv => by
      simpa only [mem_neighborFinset] using (mem_sdiff.mp (hTE hv)).1))
  have hCard : E.card = G.degree u - B.card := by
    change (G.neighborFinset u \ B).card = _
    rw [card_sdiff_of_subset hBN, G.card_neighborFinset_eq_degree]
  omega

#print axioms Context.ten_spokes_at_most_seven
#print axioms Context.ten_grade_add_spokes_le_fifteen
#print axioms Context.ten_ordinary_degree_le_eleven_of_grade_ge_nine

end Erdos151.Order67.ElevenHighThirteen
