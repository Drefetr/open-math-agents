import Order67ThirteenHighTwelveNoEightNoNineSevenLeafRows
import Order67ThirteenHighTwelveNoEightCrossingCounts

/-! Comparing every leaf's saturated maximum support excludes the common profile. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_no_nine_seven_leaf_rows_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 7) (hB : ∀ w ∈ H, bareDegree G w ≤ 9)
    (hNoA : ∀ w ∈ H, spokes G H w = 7 → bareDegree G w ≤ 8)
    (hRows : ∀ v ∈ H, spokes G H v = 7 → ∃ I : Finset (Fin 67),
      G.IsIndepSet I ∧ I.card = 12 ∧ (I ∩ H).card ≤ 8 ∧
        2 ≤ bareContacts G (I \ H) v) : False := by
  let W := H.filter (fun w => spokes G H w = 7)
  have hWH : W ⊆ H := filter_subset _ _
  have hWLe (v : Fin 67) (hv : v ∈ W) : bareContacts G H v ≤ 1 := by
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
    have hv8 := hNoA v hvH hv7
    obtain ⟨hCut, hEq⟩ := bare_row_cut (G := G) (H := H) v
    omega
  have hData (v : Fin 67) (hv : v ∈ W) :
      (W.erase v).card = 8 ∧ G.IsIndepSet (↑(W.erase v) : Set _) ∧
      (∀ w ∈ W.erase v, bareDegree G w = 8) ∧ bareContacts G (W.erase v) v = 0 ∧
      ∀ p ∈ H \ W, bareContacts G (W.erase v) p = 2 := by
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
    obtain ⟨I, hI, hI12, hWidth, hRet⟩ := hRows v hvH hv7
    obtain ⟨hS8, hSel, hZero, hCols⟩ :=
      rank_twelve_no_eight_no_nine_seven_leaf_row ctx hH hAlpha hSp hNoA hvH hI hI12 hWidth hRet
    have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega :
      0 < bareContacts G (I \ H) v)
    have hEq : I ∩ H = W.erase v := by
      ext w
      constructor
      · intro hw
        exact mem_erase.mpr ⟨fun he => hvI (he ▸ (mem_inter.mp hw).1),
          mem_filter.mpr ⟨(mem_inter.mp hw).2, (hSel w hw).2⟩⟩
      · intro hw
        obtain ⟨hwv, hwW⟩ := mem_erase.mp hw
        have hwH := hWH hwW
        refine mem_inter.mpr ⟨?_, hwH⟩
        by_contra h
        have hc := hCols w (mem_erase.mpr ⟨hwv, mem_sdiff.mpr ⟨hwH, h⟩⟩)
        have hm := card_le_card (filter_subset_filter (Bare G w) (inter_subset_right : I ∩ H ⊆ H))
        change bareContacts G (I ∩ H) w ≤ bareContacts G H w at hm
        have := hWLe w hwW
        omega
    rw [hEq] at hS8 hSel hZero hCols
    refine ⟨hS8, ?_, fun w hw => (hSel w hw).1, hZero, ?_⟩
    · rw [← hEq]
      exact hI.mono (coe_subset.mpr inter_subset_left)
    · intro p hp
      obtain ⟨hpH, hpW⟩ := mem_sdiff.mp hp
      have hpI : p ∉ I := by
        intro h
        have hpErase : p ∈ W.erase v := hEq ▸ mem_inter.mpr ⟨h, hpH⟩
        exact hpW (mem_of_mem_erase hpErase)
      exact hCols p (mem_erase.mpr ⟨fun he => hpW (he ▸ hv), mem_sdiff.mpr ⟨hpH, hpI⟩⟩)
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  have hW6 : 6 ≤ W.card := (rank_twelve_no_eight_no_nine_seven_maximum ctx hH hAlpha hSp hB hNoA
    hI.isIndepSet (hI.card_eq.trans hAlpha)).2
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < W.card by omega)
  obtain ⟨hCard, hInd, hGrade, hZero, hCols⟩ := hData v hv
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (W.erase v).card by omega)
  have hwW := mem_of_mem_erase hw
  have hw7 := (mem_filter.mp hwW).2
  obtain ⟨hwCut, hwEq⟩ := bare_row_cut (G := G) (H := H) w
  have hw8 := hGrade w hw
  have hw1 : (H.filter (Bare G w)).card = 1 := by
    change bareContacts G H w = 1
    omega
  obtain ⟨p, hp⟩ := card_pos.mp (show 0 < (H.filter (Bare G w)).card by omega)
  obtain ⟨hpH, hwp⟩ := mem_filter.mp hp
  have hpW : p ∉ W := by
    intro hpW
    by_cases hpv : p = v
    · subst p
      have hwNbr : w ∈ (W.erase v).filter (Bare G v) := mem_filter.mpr ⟨hw, flipBare hwp⟩
      have hPos := card_pos.mpr ⟨w, hwNbr⟩
      change 0 < bareContacts G (W.erase v) v at hPos
      omega
    · exact hInd hw (mem_erase.mpr ⟨hpv, hpW⟩) hwp.1.ne hwp.1
  have hpOut : p ∈ H \ W := mem_sdiff.mpr ⟨hpH, hpW⟩
  have hFilter (a : Fin 67) :
      (W.erase a).filter (Bare G p) = (W.filter (Bare G p)).erase a := by
    ext x
    simp only [mem_filter, mem_erase]
    tauto
  have hpTotal : (W.filter (Bare G p)).card = 3 := by
    have hwp' : w ∈ W.filter (Bare G p) := mem_filter.mpr ⟨hwW, flipBare hwp⟩
    have hErase := (hData w hwW).2.2.2.2 p hpOut
    change ((W.erase w).filter (Bare G p)).card = 2 at hErase
    rw [hFilter, card_erase_of_mem hwp'] at hErase
    omega
  have hpEvery (a : Fin 67) (ha : a ∈ W) : Bare G a p := by
    by_contra hn
    have haF : a ∉ W.filter (Bare G p) := fun h => hn (flipBare (mem_filter.mp h).2)
    have hErase := (hData a ha).2.2.2.2 p hpOut
    change ((W.erase a).filter (Bare G p)).card = 2 at hErase
    rw [hFilter, erase_eq_of_notMem haF, hpTotal] at hErase
    omega
  have hW9 : W.card = 9 := by
    rw [card_erase_of_mem hv] at hCard
    omega
  rw [filter_eq_self.mpr (fun a ha => flipBare (hpEvery a ha)), hW9] at hpTotal
  omega

#print axioms rank_twelve_no_eight_no_nine_seven_leaf_rows_impossible
end Erdos151.Order67
