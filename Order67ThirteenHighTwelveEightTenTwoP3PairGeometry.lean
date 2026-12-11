import Order67ThirteenHighTwelveEightTenTwoP3Isolates

/-! In an isolate terminal, an omitted leaf must place its exterior contact in the chosen pair. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame

open Finset SimpleGraph
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs exclusiveLows omitted_of_positive_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenTwoP3Frame G H}

theorem middle_has_no_exterior (f : EightTenTwoP3Frame G H) (i : Fin 2) {x : Fin 67}
    (hx : x ∈ H \ eightTenHighs G H) : ¬ Bare G (f.middle i) x := by
  classical
  intro hb
  have hD := family_degree_cut (f.path_vertex_family i 1)
  change bareContacts G (H \ eightTenHighs G H) (f.middle i) + bareContacts G (eightTenHighs G H) (f.middle i) = 2 at hD
  have hMid := f.middle_internal_contacts i
  have hpos := card_pos.mpr (show ((H \ eightTenHighs G H).filter (Bare G (f.middle i))).Nonempty from
    ⟨x,mem_filter.mpr ⟨hx,hb⟩⟩)
  change 0 < bareContacts G (H \ eightTenHighs G H) (f.middle i) at hpos
  omega

theorem leaf_exterior_card (f : EightTenTwoP3Frame G H) (i : Fin 2) {a : Fin 3} (ha : a ≠ 1) :
    (exteriorRow (G := G) (H := H) (f.path i a)).card = 1 := by
  have hb := family_degree_cut (f.path_vertex_family i a)
  have h1 := f.leaf_internal_contacts i a ha
  change bareContacts G (H \ eightTenHighs G H) (f.path i a) = 1
  omega

structure IsolateProbe (f : EightTenTwoP3Frame G H) (v : Fin 67) where
  anchors : Finset (Fin 67)
  indep : G.IsIndepSet anchors
  four : (anchors ∩ eightTenHighs G H).card = 4
  row : (anchors ∩ H) \ eightTenHighs G H = exteriorRow (G := G) (H := H) v
  omits : v ∉ anchors
  six_exclusive : 6 ≤ (exclusiveLows G H v).card
  off : ∀ w ≠ v, bareContacts G anchors w ≤ 2
  columns : ∀ w ∈ H \ anchors, bareContacts G (anchors ∩ H) w = 2

theorem isolate_probe_exists (f : EightTenTwoP3Frame G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {v : Fin 67} (hv : v ∈ f.isolateSet) : Nonempty (IsolateProbe f v) := by
  have hvP := (mem_sdiff.mp hv).1
  obtain ⟨J,hJ,_,hJ6,hJ4,hRow,hR,_,hGrade,hSp,hSix,hOff⟩ := rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha hvP (f.isolates v hv)
  have hCols := rank_twelve_eight_ten_isolate_columns hH hvP (f.isolates v hv) hJ hJ6 hRow hR hGrade hSp hOff
  have hOmit := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  exact ⟨⟨J,hJ,hJ4,hRow,hOmit,hSix,hOff,hCols⟩⟩

variable {v : Fin 67}

theorem IsolateProbe.omitted_family_exterior_in_pair (K : IsolateProbe f v)
    {x y : Fin 67} (hx : x ∈ eightTenHighs G H) (hxK : x ∉ K.anchors)
    (hy : y ∈ exteriorRow (G := G) (H := H) x) : y ∈ exteriorRow (G := G) (H := H) v := by
  classical
  obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
  have hxH := (filter_subset _ _) hx
  have hCols := K.columns x (mem_sdiff.mpr ⟨hxH,hxK⟩)
  have hyJ := rank_twelve_eight_ten_omitted_family_bare_neighbors_selected hx hCols.ge
    (mem_filter.mpr ⟨(mem_sdiff.mp hyH).1,hxy⟩)
  exact K.row ▸ mem_sdiff.mpr ⟨mem_inter.mpr ⟨hyJ,(mem_sdiff.mp hyH).1⟩,(mem_sdiff.mp hyH).2⟩

theorem IsolateProbe.middle_choice_assigns_endpoints (K : IsolateProbe f v) (i : Fin 2)
    (hi : K.anchors ∩ f.pathSet i = {f.middle i}) :
    ∀ j : Fin 3, j ≠ 1 → exteriorRow (G := G) (H := H) (f.path i j) ⊆ exteriorRow (G := G) (H := H) v := by
  intro j hj y hy
  have hxNot : f.path i j ∉ K.anchors := by
    intro hx
    have hPath : f.path i j ∈ f.pathSet i := mem_map.mpr ⟨j,mem_univ _,rfl⟩
    have h : f.path i j ∈ ({f.middle i} : Finset (Fin 67)) := hi ▸ mem_inter.mpr ⟨hx,hPath⟩
    exact hj ((f.path i).injective (mem_singleton.mp h))
  exact K.omitted_family_exterior_in_pair (f.path_vertex_family i j) hxNot hy

#print axioms IsolateProbe.middle_choice_assigns_endpoints
end Erdos151.Order67.RankTwelveCrossing.EightTenTwoP3Frame
