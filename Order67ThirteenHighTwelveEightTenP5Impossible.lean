import Order67ThirteenHighTwelveEightTenP5PathCrossings

/-! The five path highs force one low to see all three selected alternating vertices. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow)
open TwelveHighUpper (eightTenHighs exclusiveLows omitted_of_positive_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {f : EightTenP5Frame G H}

theorem IsolateFrame.twin_terminal_path_support (p : f.IsolateFrame)
    (h8 : (eightTenHighs G H).card = 8) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ4 : (J ∩ eightTenHighs G H).card = 4)
    (hRow : (J ∩ H) \ eightTenHighs G H = p.twinMates)
    (hRet : 6 ≤ bareContacts G (J \ H) p.first)
    (hCols : ∀ w ∈ H \ J, bareContacts G (J ∩ H) w = 2) : J ∩ f.pathSet = f.alternate := by
  classical
  have hp := (mem_sdiff.mp p.first_mem).1
  have hq := (mem_sdiff.mp p.second_mem).1
  have hpJ := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) p.first)
  have hPair := rank_twelve_eight_ten_isolate_pairs hp hq (f.isolates p.first p.first_mem) (f.isolates p.second p.second_mem) hJ hRow hCols
  have hqJ : p.second ∉ J := by
    intro h
    have hDisj := hPair.1 h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < p.twinMates.card by rw [p.mate_cards.1]; decide)
    have hx' : x ∈ exteriorRow (H := H) (G := G) p.second := by rw [← p.common_pair]; exact hx
    exact Finset.disjoint_left.mp hDisj hx hx'
  have hIsoSub : J ∩ f.isolateSet ⊆ ({p.single} : Finset (Fin 67)) := by
    intro x hx
    obtain ⟨hxJ,hxI⟩ := mem_inter.mp hx
    simp only [p.isolates_exact h8,mem_insert,mem_singleton] at hxI
    rcases hxI with rfl | rfl | rfl
    · exact (hpJ hxJ).elim
    · exact (hqJ hxJ).elim
    · exact mem_singleton_self _
  have hIso := card_le_card hIsoSub
  rw [card_singleton] at hIso
  have hCut := f.path_partition_count J
  exact f.path_support_three_is_alternate hJ (by omega)

theorem five_path_three_isolates_impossible (f : EightTenP5Frame G H)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) : False := by
  classical
  obtain ⟨p⟩ := f.isolate_frame_exists ctx hH hAlpha h8
  obtain ⟨_,hp8,_⟩ := mem_filter.mp (mem_sdiff.mp p.first_mem).1
  let C := bareRow G p.first \ H
  let E := exclusiveLows G H p.first
  let B := C \ E
  obtain ⟨J,hJ,_,hJ6,hJ4,hRow,hRet,_,hGrade,hSp,hSix,hOff⟩ := rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha
    (mem_sdiff.mp p.first_mem).1 (f.isolates p.first p.first_mem)
  have hCols := rank_twelve_eight_ten_isolate_columns hH (mem_sdiff.mp p.first_mem).1 (f.isolates p.first p.first_mem)
    hJ hJ6 hRow hRet hGrade hSp hOff
  have hJAlt := p.twin_terminal_path_support h8 hJ hJ4 hRow hRet.ge hCols
  have hC : C.card = 8 := by
    have hEq : C = (lows H).filter (Bare G p.first) := by ext x; simp [C,bareRow,lows,and_comm]
    rw [hEq]
    exact hp8
  have hE : E ⊆ C := fun x hx => by
    obtain ⟨hxL,hpx,_⟩ := mem_filter.mp hx
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpx⟩,(mem_sdiff.mp hxL).2⟩
  have hB : B.card ≤ 2 := by
    change (C \ E).card ≤ _
    rw [card_sdiff_of_subset hE,hC]
    change 6 ≤ E.card at hSix
    omega
  have hCross (i : Fin 5) : ∃ l ∈ B, Bare G (f.vertex i) l := by
    obtain ⟨l,hl,hxl⟩ := p.path_crossings ctx hH hAlpha i
    refine ⟨l,mem_sdiff.mpr ⟨hl,?_⟩,hxl⟩
    intro he
    have hih := (filter_subset _ _) (f.path_vertex_family i)
    have hEq := (mem_filter.mp he).2.2 (f.vertex i) hih hxl
    exact (mem_sdiff.mp p.first_mem).2 (mem_map.mpr ⟨i,mem_univ _,hEq⟩)
  obtain ⟨a,ha,ha0⟩ := hCross 0
  obtain ⟨b,hb,hb1⟩ := hCross 1
  have hStep (i j : Fin 5) (he : j.val = i.val + 1) {l : Fin 67} (hil : Bare G (f.vertex i) l) :
      ¬ Bare G (f.vertex j) l := by
    intro hjl
    have hij : i < j := by change i.val < j.val; omega
    have h := (f.path_edges i j hij).mpr he
    exact hil.2 ⟨f.vertex j,h.1.symm,hjl.1⟩
  have hab : a ≠ b := fun h => hStep 0 1 rfl ha0 (h.symm ▸ hb1)
  have hTwo : ({a,b} : Finset (Fin 67)) = B := by
    apply eq_of_subset_of_card_le (insert_subset ha (singleton_subset_iff.mpr hb))
    have hn : a ∉ ({b} : Finset (Fin 67)) := fun h => hab (mem_singleton.mp h)
    rw [card_insert_of_notMem hn,card_singleton]
    exact hB
  have hCover (i : Fin 5) : Bare G (f.vertex i) a ∨ Bare G (f.vertex i) b := by
    obtain ⟨l,hl,hit⟩ := hCross i
    simp only [← hTwo,mem_insert,mem_singleton] at hl
    exact hl.elim (fun h => Or.inl (h ▸ hit)) (fun h => Or.inr (h ▸ hit))
  have ha2 := (hCover 2).resolve_right (hStep 1 2 rfl hb1)
  have hb3 := (hCover 3).resolve_left (hStep 2 3 rfl ha2)
  have ha4 := (hCover 4).resolve_right (hStep 3 4 rfl hb3)
  have hSub : f.alternate ⊆ J.filter (Bare G a) := by
    intro x hx
    have hxJ := (mem_inter.mp (hJAlt.symm ▸ hx)).1
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hx
    have hi' : i = 0 ∨ i = 2 ∨ i = 4 := by simpa using hi
    exact mem_filter.mpr ⟨hxJ,flipBare (hi'.elim (fun h => h.symm ▸ ha0)
      (fun h => h.elim (fun h => h.symm ▸ ha2) (fun h => h.symm ▸ ha4)))⟩
  have hLow := card_le_card hSub
  have hAlt3 : f.alternate.card = 3 := by change (({0,2,4} : Finset (Fin 5)).map f.vertex).card = _; rw [card_map]; decide
  rw [hAlt3] at hLow
  change 3 ≤ bareContacts G J a at hLow
  have haV : a ≠ p.first := fun h => (mem_sdiff.mp (mem_sdiff.mp ha).1).2
    (h.symm ▸ (filter_subset _ _) (mem_sdiff.mp p.first_mem).1)
  have hHigh := hOff a haV
  omega

#print axioms five_path_three_isolates_impossible
end Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame
