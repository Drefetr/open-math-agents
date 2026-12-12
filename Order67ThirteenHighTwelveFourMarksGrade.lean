import Order67ThirteenHighTwelveFourMarksEleven

/-! Unmarked high neighbourhoods cannot support the forbidden eleven. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}

private theorem mark_contact_zero (h : Conclusion G H) :
    ∀ y ∈ H, spokes G H y = 8 → bareContacts G H y = 0 := by
  intro y hy h8
  apply card_eq_zero.mpr
  exact eq_empty_iff_forall_notMem.mpr (fun v hv =>
    (h.1 y hy h8).1 v (mem_filter.mp hv).1 (mem_filter.mp hv).2.1)

theorem high_neighbours_and_marks (h : Conclusion G H) (hH : H.card = 13)
    (hxH : x ∈ H) (hx8 : spokes G H x ≠ 8) :
    bareContacts G H x + (H.filter (fun y => spokes G H y = 8)).card ≤ 12 := by
  let M := H.filter (fun y => spokes G H y = 8)
  have hx : x ∈ H \ M := mem_sdiff.mpr ⟨hxH,fun hx => hx8 (mem_filter.mp hx).2⟩
  have hSub : H.filter (Bare G x) ⊆ (H \ M).erase x := by
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    exact mem_erase.mpr ⟨hxy.1.ne.symm,mem_sdiff.mpr ⟨hyH,fun hyM =>
      (h.1 y hyH (mem_filter.mp hyM).2).1 x hxH hxy.1.symm⟩⟩
  have hSize := card_le_card hSub
  have hStrict : bareContacts G H x < (H \ M).card := hSize.trans_lt (card_lt_card (erase_ssubset hx))
  have hPart : (H \ M).card + M.card = 13 := by
    have hmH : M ⊆ H := filter_subset _ _
    simpa only [inter_eq_right.mpr hmH,hH] using card_sdiff_add_card_inter H M
  change bareContacts G H x + M.card ≤ 12
  omega

theorem four_marks_high_neighbour_eleven_impossible (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hm : 4 ≤ (H.filter (fun y => spokes G H y = 8)).card) (hxH : x ∈ H)
    (hb : 10 ≤ bareDegree G x) {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (h11 : I.card = 11)
    (hAdj : ∀ y ∈ I, G.Adj x y) (hRow : bareRow G x ⊆ I) : False := by
  have hx8 : spokes G H x ≠ 8 := fun h8 => by have := marked_grade h x hxH h8; omega
  obtain ⟨hCut,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
  rw [hEq] at hCut
  have hCap := high_neighbours_and_marks h hH hxH hx8
  have hLow : 2 ≤ spokes G H x := by omega
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) hI
  refine e.mark_free_eleven_low_root_impossible ctx hH hAlpha (mark_contact_zero h) hm h11 ?_ hxH hx8 ?_
  · apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    obtain ⟨hyI,hyM⟩ := mem_inter.mp hy
    obtain ⟨hyH,hy8⟩ := mem_filter.mp hyM
    exact (h.1 y hyH hy8).1 x hxH (hAdj y hyI).symm
  · apply hLow.trans
    apply card_le_card
    intro y hy
    obtain ⟨hyL,hxy⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hRow (mem_filter.mpr ⟨mem_univ _,hxy⟩),(mem_sdiff.mp hyL).2⟩,hxy⟩

theorem four_marks_grade_ten_pure (ctx : ManyHigh.Context G H) (hH : H.card = 13)
    (hAlpha : G.indepNum = 12) (h : Conclusion G H)
    (hm : 4 ≤ (H.filter (fun y => spokes G H y = 8)).card) (hxH : x ∈ H) :
    bareDegree G x ≤ 10 ∧ (bareDegree G x = 10 → ∀ y, G.Adj x y → Bare G x y) := by
  let A := bareRow G x
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent x
  have hSize : A.card = bareDegree G x := TwelveHighUpper.bare_row_card x
  have hAdj (y : Fin 67) (hy : y ∈ A) : G.Adj x y := (mem_filter.mp hy).2.1
  constructor
  · by_contra! hBig
    have hTop := (h.2 x hxH).1
    exact four_marks_high_neighbour_eleven_impossible ctx hH hAlpha h hm hxH (by omega)
      hA (by omega) hAdj Subset.rfl
  · intro hTen y hxy
    by_contra hNot
    have hyA : y ∉ A := fun hy => hNot (mem_filter.mp hy).2
    have hI : G.IsIndepSet (insert y A : Finset (Fin 67)) := indep_insert_of_misses hA (fun v hv hyv =>
      (mem_filter.mp hv).2.2 ⟨y,hxy.symm,hyv⟩)
    apply four_marks_high_neighbour_eleven_impossible ctx hH hAlpha h hm hxH (by omega) hI
      (by rw [card_insert_of_notMem hyA,hSize,hTen])
    · intro v hv
      rcases mem_insert.mp hv with rfl | hv
      · exact hxy
      · exact hAdj v hv
    · exact subset_insert _ _

theorem four_marks_original_grade_ten_pure (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun x => 6 ≤ bareDegree G x)
    4 ≤ (H.filter (fun y => spokes G H y = 8)).card → ∀ x ∈ H,
      bareDegree G x ≤ 10 ∧ (bareDegree G x = 10 → ∀ y, G.Adj x y → Bare G x y) := by
  intro H hm
  have hH : H.card = 13 := hHigh
  have hLow (x : Fin 67) (hx : x ∉ H) : bareDegree G x ≤ 5 := by
    by_contra! hb
    exact hx (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hSp (x : Fin 67) (_ : x ∈ H) : spokes G H x ≤ 8 := bare_low_spokes_le_eight hG hNo14 hLow x
  have ctx : ManyHigh.Context G H := ⟨hG,hNo14,by omega,hLow,hSp⟩
  have h := original_graph_after_isolation hG hHigh hNo14 hAlpha ((by decide : 1 ≤ 4).trans hm)
  exact fun _ hx => four_marks_grade_ten_pure ctx hH hAlpha h hm hx

#print axioms high_neighbours_and_marks
#print axioms four_marks_high_neighbour_eleven_impossible
#print axioms four_marks_grade_ten_pure
#print axioms four_marks_original_grade_ten_pure
end Erdos151.Order67.AfterIsolation
