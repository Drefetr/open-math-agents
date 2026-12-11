import Order67ThirteenHighTwelveNoPTenMixedHighStructureRound4
import Order67ThirteenHighTwelveNoPTenMixedCentersNineRound4
/-! No two exterior centers can be joined by a bare edge. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes bare_grade_spoke_split)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_centers_no_bare_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10) :
    ∀ p ∈ H \ H.filter (fun x => spokes G H x = 8),
      ∀ q ∈ H \ H.filter (fun x => spokes G H x = 8), ¬ Bare G p q := by
  let U := H.filter (fun x => spokes G H x = 8)
  let X := H \ U
  have hStruct := rank_twelve_no_p_ten_mixed_high_structure_round4 ctx hH hAlpha hP h10
  change X.card = 3 ∧ _ at hStruct
  have hCenter := rank_twelve_no_p_ten_mixed_centers_grade_nine_round4 ctx hH hAlpha hP h10
  intro p hpX q hqX hpq
  have hpqne : p ≠ q := hpq.1.ne
  have hqErase : q ∈ X.erase p := mem_erase.mpr ⟨ Ne.symm hpqne,hqX⟩
  have hRem : ((X.erase p).erase q).card = 1 := by
    rw [card_erase_of_mem hqErase,card_erase_of_mem hpX,hStruct.1]
  obtain ⟨ r,hrRem⟩ := card_pos.mp (by omega : 0 < ((X.erase p).erase q).card)
  have hrX : r ∈ X := mem_of_mem_erase (mem_of_mem_erase hrRem)
  have hrq : r ≠ q := (mem_erase.mp hrRem).1
  have hrp : r ≠ p := (mem_erase.mp (mem_erase.mp hrRem).2).1
  obtain ⟨ hr7,hr9,hr2,u,huU,hur⟩ := hStruct.2.1 r hrX
  have hrH := (mem_sdiff.mp hrX).1
  have hr8 : spokes G H r ≠ 8 := fun he => (mem_sdiff.mp hrX).2 (mem_filter.mpr ⟨ hrH,he⟩)
  obtain ⟨ J,hJ,hJ12,hJ7,hJX,hJ6,hRet,hCols,hRaw,hAll9,hNoEx⟩ :=
    rank_twelve_no_p_ten_mixed_terminal_saturated_round4 ctx hH hAlpha hP h10
      (mem_filter.mp huU).1 (mem_filter.mp huU).2 hrH hr8 hur.1
  have hOmit (t : Fin 67) (htX : t ∈ X) (htr : t ≠ r) : t ∉ J := by
    intro htJ
    have htJX : t ∈ J ∩ X := mem_inter.mpr ⟨ htJ,htX⟩
    rw [hJX] at htJX
    exact htr (mem_singleton.mp htJX)
  have hpJ := hOmit p hpX (Ne.symm hrp)
  have hqJ := hOmit q hqX (Ne.symm hrq)
  have hpH := (mem_sdiff.mp hpX).1
  have hqH := (mem_sdiff.mp hqX).1
  have hpU : p ∉ U := (mem_sdiff.mp hpX).2
  have hpu : p ≠ u := by intro he; subst p; exact hpU huU
  have hCross := hCols p (mem_erase.mpr ⟨ hpu,mem_sdiff.mpr ⟨ hpH,hpJ⟩⟩)
  change (if p ∈ U then 1 else 2) ≤ bareContacts G (J ∩ H) p at hCross
  rw [if_neg hpU] at hCross
  let B := (J ∩ H).filter (Bare G p)
  let C := H.filter (Bare G p)
  have hB2 : 2 ≤ B.card := hCross
  have hqC : q ∈ C := mem_filter.mpr ⟨ hqH,hpq⟩
  have hqB : q ∉ B := fun h => hqJ (mem_inter.mp (mem_filter.mp h).1).1
  have hSub : insert q B ⊆ C := by
    intro t ht
    rcases mem_insert.mp ht with he | he
    · subst t; exact hqC
    · exact mem_filter.mpr ⟨ (mem_inter.mp (mem_filter.mp he).1).2,(mem_filter.mp he).2⟩
  have hc := card_le_card hSub
  rw [card_insert_of_notMem hqB] at hc
  have hpType := hCenter p hpX
  have hs := bare_grade_spoke_split (G := G) (H := H) p
  change bareDegree G p = spokes G H p + C.card at hs
  omega
#print axioms rank_twelve_no_p_ten_mixed_centers_no_bare_round4
end Erdos151.Order67
