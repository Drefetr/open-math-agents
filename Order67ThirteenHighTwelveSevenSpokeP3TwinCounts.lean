import Order67ThirteenHighTwelveSevenSpokeP3Residual
import Order67ThirteenHighThirteenQEmpty

/-! A residual column divides its two probe contacts between the path ends and the chosen pair. -/
namespace Erdos151.Order67.RankTwelveCrossing.SevenTenP3Frame

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)
open ThirteenHighThirteen (bareContacts_union_disjoint)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {k : ℕ}

open Classical in
theorem endpoint_row (F : SevenTenP3Frame G H k) {i : Fin 3} {x : Fin 67}
    (hi : i = 0 ∨ i = 2) (hx : (H \ eightTenHighs G H).filter (Bare G (F.path i)) = {x}) :
    H.filter (Bare G (F.path i)) = {F.path 1,x} := by
  let P := eightTenHighs G H
  have hix : x ∈ (H \ P).filter (Bare G (F.path i)) := hx.symm ▸ mem_singleton_self x
  have h1 : Bare G (F.path i) (F.path 1) := hi.elim
    (fun h => h.symm ▸ (F.path_adjacency 0 1 (by decide)).mpr (by decide))
    (fun h => h.symm ▸ flipBare ((F.path_adjacency 1 2 (by decide)).mpr (by decide)))
  have hxNe : F.path 1 ∉ ({x} : Finset (Fin 67)) := fun h =>
    (mem_sdiff.mp (mem_filter.mp hix).1).2 ((mem_singleton.mp h) ▸ F.path_family 1)
  symm
  apply eq_of_subset_of_card_le
  · exact insert_subset (mem_filter.mpr ⟨(filter_subset _ _) (F.path_family 1),h1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp hix).1).1,(mem_filter.mp hix).2⟩))
  · rw [card_insert_of_notMem hxNe,card_singleton]
    exact (SixHubPathFrame.family_high_contacts_two (F.path_family i)).le

open Classical in
theorem twin_residual_family_filter (F : SevenTenP3Frame G H k) {u v x : Fin 67}
    (hCover : univ.map F.isolates = sevenTenP3IsolateClass F u ∪ sevenTenP3IsolateClass F v)
    (hx : x ∈ twinResidual G H u v) :
    (eightTenHighs G H).filter (Bare G x) ⊆ {F.path 0,F.path 2} := by
  intro y hy
  obtain ⟨hyP,hxy⟩ := mem_filter.mp hy
  rcases mem_union.mp (F.exhaustive ▸ hyP) with h | h
  · obtain ⟨i,_,rfl⟩ := mem_map.mp h
    fin_cases i
    · exact mem_insert_self _ _
    · exact (F.pathFrame.path_center_misses_exterior (mem_sdiff.mp hx).1 (flipBare hxy)).elim
    · exact mem_insert_of_mem (mem_singleton_self _)
  · exact (F.twin_residual_misses_isolates hCover hx y h hxy).elim

open Classical in
theorem twin_residual_column (F : SevenTenP3Frame G H k) {u v x : Fin 67}
    (K : F.TwinProbe u) (hux : x ∈ twinResidual G H u v)
    (hEnds : (eightTenHighs G H).filter (Bare G x) ⊆ {F.path 0,F.path 2})
    (hxO : x ∉ K.anchors) :
    bareContacts G (isolateExterior G H u) x + bareContacts G (eightTenHighs G H) x = 2 := by
  let P := eightTenHighs G H
  have hSelected : (K.anchors ∩ P).filter (Bare G x) = P.filter (Bare G x) := by
    apply Subset.antisymm (filter_subset_filter _ inter_subset_right)
    intro t ht
    have htSel : t ∈ K.anchors := by
      have h := hEnds ht
      rw [mem_insert,mem_singleton] at h
      exact h.elim (fun he => he.symm ▸ K.left_selected) (fun he => he.symm ▸ K.right_selected)
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨htSel,(mem_filter.mp ht).1⟩,(mem_filter.mp ht).2⟩
  have hEqual : (K.anchors ∩ H) ∩ P = K.anchors ∩ P := by
    ext t
    simp only [mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,(filter_subset _ _) h.2⟩,h.2⟩⟩
  have hAdd := bareContacts_partition (G := G) (I := K.anchors ∩ H) (H := P) x
  rw [K.row,hEqual] at hAdd
  change _ + ((K.anchors ∩ P).filter (Bare G x)).card = _ at hAdd
  rw [hSelected,K.columns x (mem_sdiff.mpr ⟨(mem_sdiff.mp (mem_sdiff.mp hux).1).1,hxO⟩)] at hAdd
  exact hAdd

open Classical in
theorem twin_residual_high_total (F : SevenTenP3Frame G H k) {u v x : Fin 67}
    (hDisjoint : Disjoint (isolateExterior G H u) (isolateExterior G H v)) :
    bareContacts G H x = bareContacts G (eightTenHighs G H) x +
      bareContacts G (isolateExterior G H u) x + bareContacts G (isolateExterior G H v) x +
      bareContacts G (twinResidual G H u v) x := by
  let P := eightTenHighs G H
  let X := H \ P
  let A := isolateExterior G H u
  let B := isolateExterior G H v
  have hX := bareContacts_partition (G := G) (I := H) (H := P) x
  rw [inter_eq_right.mpr (show P ⊆ H from filter_subset _ _)] at hX
  change bareContacts G (H \ eightTenHighs G H) x + bareContacts G (eightTenHighs G H) x =
    bareContacts G H x at hX
  have hR := bareContacts_partition (G := G) (I := X) (H := A ∪ B) x
  rw [inter_eq_right.mpr (union_subset (SixIsolateProbe.pair_outside u) (SixIsolateProbe.pair_outside v)),
    bareContacts_union_disjoint hDisjoint] at hR
  change bareContacts G (twinResidual G H u v) x + _ = bareContacts G (H \ eightTenHighs G H) x at hR
  omega

#print axioms twin_residual_column
#print axioms twin_residual_high_total

open Classical in
theorem endpoint_mate_high_total (F : SevenTenP3Frame G H k) {u v x : Fin 67}
    (hu : u ∈ univ.map F.isolates) (hv : v ∈ univ.map F.isolates)
    (hUV : isolateExterior G H u ≠ isolateExterior G H v) (K : F.TwinProbe u) (L : F.TwinProbe v)
    (hZ : (twinResidual G H u v).card = 2) (hx : x ∈ twinResidual G H u v)
    (hCover : univ.map F.isolates = sevenTenP3IsolateClass F u ∪ sevenTenP3IsolateClass F v)
    (hAx : Bare G (F.path 0) x) :
    let r := bareContacts G (eightTenHighs G H) x
    bareContacts G (isolateExterior G H u) x + r = 2 ∧
      bareContacts G (isolateExterior G H v) x + r = 2 ∧
      4 - r ≤ bareContacts G H x ∧ bareContacts G H x + r ≤ 5 := by
  intro r
  let Z := twinResidual G H u v
  have hEnds := F.twin_residual_family_filter hCover hx
  have hUK := F.twin_residual_column K hx hEnds (fun h => K.indep K.left_selected h hAx.1.ne hAx.1)
  have hSwap : x ∈ twinResidual G H v u := by simpa only [twinResidual,union_comm] using hx
  have hVL := F.twin_residual_column L hSwap hEnds (fun h => L.indep L.left_selected h hAx.1.ne hAx.1)
  have hHigh := F.twin_residual_high_total (x := x) (F.twin_pairs_disjoint hu hv hUV K)
  have hSub : Z.filter (Bare G x) ⊆ Z.erase x := fun y hy =>
    mem_erase.mpr ⟨(mem_filter.mp hy).2.1.ne.symm,(mem_filter.mp hy).1⟩
  have hOne := card_le_card hSub
  rw [card_erase_of_mem (show x ∈ Z from hx),show Z.card = 2 from hZ] at hOne
  change bareContacts G (twinResidual G H u v) x ≤ 1 at hOne
  have hUK' : bareContacts G (isolateExterior G H u) x + r = 2 := hUK
  have hVL' : bareContacts G (isolateExterior G H v) x + r = 2 := hVL
  refine ⟨hUK',hVL',?_,?_⟩ <;> dsimp [r] at * <;> omega

#print axioms endpoint_mate_high_total
end Erdos151.Order67.RankTwelveCrossing.SevenTenP3Frame
