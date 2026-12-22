import Order67ThirteenHighTwelveEightTenC4Pairs
import Order67ThirteenHighTwelveEightTenIsolateLabels
import Order67ThirteenHighTwelveTenSevenExteriorPure

/-! The two isolate-pair exterior groups are joined to the remaining single high. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenC4Frame

open Finset SimpleGraph
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenC4Frame G H)

private def cycleEdge (i j : Fin 4) : Prop := i.val + 1 = j.val ∨ (i.val = 0 ∧ j.val = 3)

private theorem cycle_two_neighbors : ∀ i : Fin 4, ∃ j k : Fin 4,
    j ≠ k ∧ (cycleEdge i j ∨ cycleEdge j i) ∧ (cycleEdge i k ∨ cycleEdge k i) := by unfold cycleEdge; decide

theorem cycle_no_exterior {x y : Fin 67} (hx : x ∈ f.cycleSet) (hy : y ∈ H \ eightTenHighs G H) : ¬ Bare G x y := by
  classical
  obtain ⟨i,_,rfl⟩ := mem_map.mp hx
  obtain ⟨j,k,hjk,hij,hik⟩ := cycle_two_neighbors i
  have hEdge (a b : Fin 4) : cycleEdge a b ∨ cycleEdge b a → Bare G (f.vertex a) (f.vertex b) :=
    fun h => h.elim (f.cycle_edges a b) (fun he => flipBare (f.cycle_edges b a he))
  let T := ({f.vertex j, f.vertex k} : Finset (Fin 67))
  have hT : T.card = 2 := by
    have hn : f.vertex j ∉ ({f.vertex k} : Finset (Fin 67)) := fun h => hjk (f.vertex.injective (mem_singleton.mp h))
    simp [T,card_insert_of_notMem hn]
  have hTSub : T ⊆ f.cycleSet := by
    apply insert_subset (mem_map.mpr ⟨j,mem_univ _,rfl⟩)
    exact singleton_subset_iff.mpr (mem_map.mpr ⟨k,mem_univ _,rfl⟩)
  have hP : eightTenHighs G H ⊆ H := filter_subset _ _
  have hiP := f.cycle_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩)
  obtain ⟨_,hi8,hi10⟩ := mem_filter.mp hiP
  obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) (f.vertex i)
  have hiD : bareContacts G H (f.vertex i) = 2 := by omega
  have hyT : y ∉ T := fun h => (mem_sdiff.mp hy).2 (f.cycle_subset (hTSub h))
  intro hiy
  have hSub : insert y T ⊆ H.filter (Bare G (f.vertex i)) := by
    apply insert_subset (mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hiy⟩)
    intro u hu
    have huH := hP (f.cycle_subset (hTSub hu))
    have huT : u = f.vertex j ∨ u = f.vertex k := by simpa [T] using hu
    exact mem_filter.mpr ⟨huH,huT.elim (fun h => h.symm ▸ hEdge i j hij) (fun h => h.symm ▸ hEdge i k hik)⟩
  have h := card_le_card hSub
  change _ ≤ bareContacts G H (f.vertex i) at h
  rw [card_insert_of_notMem hyT,hT,hiD] at h
  omega

variable {f}

theorem IsolatePairs.mate_subsets (p : f.IsolatePairs) :
    p.leftMates ⊆ H \ eightTenHighs G H ∧ p.rightMates ⊆ H \ eightTenHighs G H := by
  classical
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < p.left.card by rw [p.left_card]; decide)
  obtain ⟨b,hb⟩ := card_pos.mp (show 0 < p.right.card by rw [p.right_card]; decide)
  exact ⟨p.left_rows a ha ▸ filter_subset _ _,p.right_rows b hb ▸ filter_subset _ _⟩

theorem IsolatePairs.left_mate_two (p : f.IsolatePairs) {y : Fin 67} (hy : y ∈ p.leftMates) :
    2 ≤ bareContacts G (eightTenHighs G H) y := by
  classical
  have hSub : p.left ⊆ (eightTenHighs G H).filter (Bare G y) := by
    intro x hx
    have hyx : y ∈ (H \ eightTenHighs G H).filter (Bare G x) := (p.left_rows x hx).symm ▸ hy
    have hxI : x ∈ f.isolateSet := p.isolate_cover ▸ mem_union_left _ hx
    exact mem_filter.mpr ⟨(mem_sdiff.mp hxI).1,flipBare (mem_filter.mp hyx).2⟩
  have h := card_le_card hSub
  rwa [p.left_card] at h

def IsolatePairs.swap (p : f.IsolatePairs) : f.IsolatePairs :=
  ⟨p.right,p.left,p.rightMates,p.leftMates,p.right_card,p.left_card,p.right_mate_card,p.left_mate_card,
    (union_comm _ _).trans p.isolate_cover,p.isolates_disjoint.symm,p.mates_disjoint.symm,p.right_rows,p.left_rows⟩

theorem IsolatePairs.left_mates_profile (p : f.IsolatePairs)
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    {z : Fin 67} (hz : z ∈ (H \ eightTenHighs G H) \ (p.leftMates ∪ p.rightMates)) :
    ∀ y ∈ p.leftMates, bareDegree G y = 10 ∧ ElevenHighThirteen.spokes G H y = 7 ∧ Bare G y z ∧ PureAt G y := by
  classical
  let P := eightTenHighs G H
  let X := H \ P
  have hzX : z ∈ X := (mem_sdiff.mp hz).1
  have hzNo := (mem_sdiff.mp hz).2
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < p.left.card by rw [p.left_card]; decide)
  have haI : a ∈ f.isolateSet := p.isolate_cover ▸ mem_union_left _ ha
  have haP := (mem_sdiff.mp haI).1
  obtain ⟨J,hJ,_,hJ6,hJ4,hRow,hRet,_,hGrade,hSp,_,hOff⟩ :=
    rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha haP (f.isolates a haI)
  have hCols := rank_twelve_eight_ten_isolate_columns hH haP (f.isolates a haI) hJ hJ6 hRow hRet hGrade hSp hOff
  have hEq : X.filter (Bare G a) = p.leftMates := p.left_rows a ha
  have hD : (J ∩ H) \ P = p.leftMates := hRow.trans hEq
  have hzJ : z ∉ J := by
    intro h
    have hL : z ∈ (J ∩ H) \ P := mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,(mem_sdiff.mp hzX).1⟩,(mem_sdiff.mp hzX).2⟩
    exact hzNo (mem_union_left _ (hD ▸ hL))
  have hZNoContact (x : Fin 67) (hx : x ∈ P) : ¬ Bare G z x := by
    intro hb
    by_cases hc : x ∈ f.cycleSet
    · exact f.cycle_no_exterior hc hzX (flipBare hb)
    · have hxIso : x ∈ f.isolateSet := mem_sdiff.mpr ⟨hx,hc⟩
      have hxIn : x ∈ p.left ∪ p.right := p.isolate_cover.symm ▸ hxIso
      have hxZ : z ∈ X.filter (Bare G x) := mem_filter.mpr ⟨hzX,flipBare hb⟩
      rcases mem_union.mp hxIn with h | h
      · exact hzNo (mem_union_left _ (p.left_rows x h ▸ hxZ))
      · exact hzNo (mem_union_right _ (p.right_rows x h ▸ hxZ))
  have hSub : (J ∩ H).filter (Bare G z) ⊆ p.leftMates := fun x hx => by
    obtain ⟨hxJ,hzx⟩ := mem_filter.mp hx
    exact hD ▸ mem_sdiff.mpr ⟨hxJ,fun h => hZNoContact x h hzx⟩
  have hZCol := hCols z (mem_sdiff.mpr ⟨(mem_sdiff.mp hzX).1,hzJ⟩)
  have hZEq : (J ∩ H).filter (Bare G z) = p.leftMates := by
    apply eq_of_subset_of_card_le hSub
    change _ ≤ bareContacts G (J ∩ H) z
    rw [hZCol,p.left_mate_card]
  intro y hy
  have hyPair : y ∈ X.filter (Bare G a) := hEq.symm ▸ hy
  obtain ⟨hy10,hy7⟩ := rank_twelve_eight_ten_isolate_pair_labels ctx hH hAlpha haP (f.isolates a haI)
    hJ4 hRow hGrade hSp (fun y hy => p.left_mate_two (hEq ▸ hy)) y hyPair
  have hyz : Bare G y z := flipBare (mem_filter.mp (hZEq.symm ▸ hy)).2
  have hyH := (mem_sdiff.mp (p.mate_subsets.1 hy)).1
  exact ⟨hy10,hy7,hyz,rank_twelve_ten_seven_pure_with_exterior_mate ctx hH hAlpha hyH hy10 hy7 hzX hyz⟩

#print axioms cycle_no_exterior
#print axioms IsolatePairs.left_mates_profile
end Erdos151.Order67.RankTwelveCrossing.EightTenC4Frame
