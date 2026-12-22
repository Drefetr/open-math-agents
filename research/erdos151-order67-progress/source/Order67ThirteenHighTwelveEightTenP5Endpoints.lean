import Order67ThirteenHighTwelveEightTenP5IsolateFrame

/-! The two path endpoints must use the single isolate's exterior pair. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenP5Frame G H}

theorem IsolateFrame.endpoints_use_single_mates (p : f.IsolateFrame)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) :
    ∀ i : Fin 5, i = 0 ∨ i = 4 → exteriorRow (H := H) (G := G) (f.vertex i) ⊆ p.singleMates := by
  classical
  let P := eightTenHighs G H
  have hp := (mem_sdiff.mp p.first_mem).1
  have hq := (mem_sdiff.mp p.second_mem).1
  have hr := (mem_sdiff.mp p.single_mem).1
  have hIsoP := f.isolates p.first p.first_mem
  have hIsoQ := f.isolates p.second p.second_mem
  have hIsoR := f.isolates p.single p.single_mem
  obtain ⟨J,hJ,_,hJ6,hJ4,hRow,hRet,_,hGrade,hSp,_,hOff⟩ := rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hr hIsoR
  have hCols := rank_twelve_eight_ten_isolate_columns hH hr hIsoR hJ hJ6 hRow hRet hGrade hSp hOff
  have hRow' : (J ∩ H) \ P = p.singleMates := hRow
  have hpJ := rank_twelve_eight_ten_isolate_selected_of_disjoint hr hp hIsoR hIsoP hJ hRow hCols p.disjoint_pairs.symm
  have hDi : Disjoint p.singleMates (exteriorRow (H := H) (G := G) p.second) := p.common_pair ▸ p.disjoint_pairs.symm
  have hqJ := rank_twelve_eight_ten_isolate_selected_of_disjoint hr hq hIsoR hIsoQ hJ hRow hCols hDi
  have hIsoSub : ({p.first,p.second} : Finset (Fin 67)) ⊆ J ∩ f.isolateSet :=
    insert_subset (mem_inter.mpr ⟨hpJ,p.first_mem⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hqJ,p.second_mem⟩))
  have hIso2 := card_le_card hIsoSub
  have hNe : p.first ∉ ({p.second} : Finset (Fin 67)) := fun h => p.first_second_ne (mem_singleton.mp h)
  rw [card_insert_of_notMem hNe,card_singleton] at hIso2
  have hSplit := f.path_partition_count J
  have hPath2 : (J ∩ f.pathSet).card ≤ 2 := by omega
  have hEither := f.path_support_alternates hJ (rank_twelve_eight_ten_isolate_complement_independent ctx hH hAlpha hCols)
  have hAlt3 : f.alternate.card = 3 := by change (({0,2,4} : Finset (Fin 5)).map f.vertex).card = _; rw [card_map]; decide
  have hPathEq : J ∩ f.pathSet = f.otherAlternate := hEither.resolve_left (fun h => by rw [h,hAlt3] at hPath2; omega)
  intro i hi x hx
  have hiJ : f.vertex i ∉ J := by
    intro h
    have hiPath : f.vertex i ∈ f.pathSet := mem_map.mpr ⟨i,mem_univ _,rfl⟩
    have hz : f.vertex i ∈ f.otherAlternate := hPathEq ▸ mem_inter.mpr ⟨h,hiPath⟩
    obtain ⟨j,hj,hji⟩ := mem_map.mp hz
    have hj' : j = 1 ∨ j = 3 := by simpa using hj
    have he := f.vertex.injective hji
    subst j
    rcases hi with rfl | rfl <;> rcases hj' with h | h <;> contradiction
  have hiH := (filter_subset _ _) (f.path_vertex_family i)
  have hi2 := (hCols (f.vertex i) (mem_sdiff.mpr ⟨hiH,hiJ⟩)).ge
  obtain ⟨hxX,hix⟩ := mem_filter.mp hx
  have hxJ := rank_twelve_eight_ten_omitted_family_bare_neighbors_selected (f.path_vertex_family i) hi2
    (mem_filter.mpr ⟨(mem_sdiff.mp hxX).1,hix⟩)
  exact hRow' ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,(mem_sdiff.mp hxX).1⟩,(mem_sdiff.mp hxX).2⟩

#print axioms IsolateFrame.endpoints_use_single_mates

structure PathMates (p : f.IsolateFrame) where
  start : Fin 67
  finish : Fin 67
  distinct : start ≠ finish
  mates_exact : p.singleMates = {start,finish}
  start_bare : Bare G (f.vertex 0) start
  finish_bare : Bare G (f.vertex 4) finish

theorem IsolateFrame.path_mates_exists (p : f.IsolateFrame)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) : Nonempty (PathMates p) := by
  classical
  let P := eightTenHighs G H
  let B := exteriorRow (H := H) (G := G)
  have b0 := f.path_endpoint_exterior_positive (i := 0) (Or.inl rfl)
  have b4 := f.path_endpoint_exterior_positive (i := 4) (Or.inr rfl)
  change 1 ≤ (B (f.vertex 0)).card at b0
  change 1 ≤ (B (f.vertex 4)).card at b4
  obtain ⟨a,ha⟩ := card_pos.mp b0
  obtain ⟨b,hb⟩ := card_pos.mp b4
  have haM := p.endpoints_use_single_mates ctx hH hAlpha 0 (Or.inl rfl) ha
  have hbM := p.endpoints_use_single_mates ctx hH hAlpha 4 (Or.inr rfl) hb
  have h0a := (mem_filter.mp ha).2
  have h4b := (mem_filter.mp hb).2
  have hab : a ≠ b := by
    intro he
    subst b
    have hra := (mem_filter.mp (show a ∈ B p.single from haM)).2
    have hR : ({f.vertex 0, f.vertex 4, p.single} : Finset (Fin 67)) ⊆ P.filter (Bare G a) :=
      insert_subset (mem_filter.mpr ⟨f.path_vertex_family 0,flipBare h0a⟩)
        (insert_subset (mem_filter.mpr ⟨f.path_vertex_family 4,flipBare h4b⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp p.single_mem).1,flipBare hra⟩)))
    have h04 : f.vertex 0 ≠ f.vertex 4 := fun h => (by decide : (0 : Fin 5) ≠ 4) (f.vertex.injective h)
    have hPr (i : Fin 5) : f.vertex i ≠ p.single := fun h =>
      (mem_sdiff.mp p.single_mem).2 (h ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩)
    have hn0 : f.vertex 0 ∉ ({f.vertex 4,p.single} : Finset (Fin 67)) := by simp [h04,hPr]
    have hn4 : f.vertex 4 ∉ ({p.single} : Finset (Fin 67)) := by simp [hPr]
    have h := card_le_card hR
    rw [card_insert_of_notMem hn0,card_insert_of_notMem hn4,card_singleton] at h
    change 3 ≤ bareContacts G P a at h
    have hCap : bareContacts G P a ≤ 2 := f.exterior_family_cap ctx hH hAlpha h8 a (mem_filter.mp ha).1
    omega
  have hEq : p.singleMates = {a,b} := by
    symm
    apply eq_of_subset_of_card_le (insert_subset haM (singleton_subset_iff.mpr hbM))
    have han : a ∉ ({b} : Finset (Fin 67)) := fun h => hab (mem_singleton.mp h)
    rw [p.mate_cards.2,card_insert_of_notMem han,card_singleton]
  exact ⟨⟨a,b,hab,hEq,h0a,h4b⟩⟩

#print axioms IsolateFrame.path_mates_exists
end Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame
