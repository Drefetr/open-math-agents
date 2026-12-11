import Order67ThirteenHighTwelveNoEightAllNineEightAStar
import Order67ThirteenHighTwelveNoEightNoTenOneLowerComponentCount
import Order67ThirteenHighTwelveNoEightNoTenOneLowerTerminalExclusive

/-! The actual star probes omit their hub and retain five lows unique among the remaining highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (exclusiveLows)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_eight_a_star_actual_probe
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hwH : w ∈ H) (haH : a ∈ H) (ha7 : spokes G H a = 7)
    (hReg : ∀ v ∈ H.erase w, bareContacts G (H.erase w) v = 2)
    (hOmit : ∀ S ⊆ H, G.IsIndepSet S → S.card = 6 → (∑ v ∈ S, (7 - spokes G H v)) ≤ 2 →
      (∀ v ∈ H \ S, bareContacts G S v ≤ 2) → w ∉ S) :
    ∃ X ∈ oneLowerAProbe G H (H.erase w), a ∉ X ∧
      ∃ R : Finset (Fin 67), R ⊆ lows H ∧ R ⊆ exclusiveLows G (H.erase w) a ∧ 5 ≤ R.card := by
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, _, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp haH (hB a haH) ha7
  let S := J ∩ H
  let P := H.erase w
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
  have hSH : S ⊆ H := inter_subset_right
  have hCols (v : Fin 67) (hv : v ∈ H \ S) : bareContacts G S v ≤ 2 := by
    obtain ⟨hvH, hvS⟩ := mem_sdiff.mp hv
    by_cases he : v = a
    · subst v
      have hc := RankTwelveCrossing.all_nine_bare_degree_cut hB haH
      have h := card_le_card (filter_subset_filter (Bare G a) hSH)
      change bareContacts G S a ≤ bareContacts G H a at h
      omega
    · have hvJ : v ∉ J := fun h => hvS (mem_inter.mpr ⟨h, hvH⟩)
      have hc := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess ctx hH hAlpha haH hJ hLocal
        hJ11 hWidth hRet hTotal (fun x hx => (hB x (mem_inter.mp hx).2).le) hvJ he
      exact (card_le_card (filter_subset_filter _ (inter_subset_left : S ⊆ J))).trans hc
  have hDef := rank_twelve_eleven_retaining_five_deficit_le_two ctx hH hAlpha hSp haH hJ hJ11 hRet
  have hwS := hOmit S hSH (hJ.mono (coe_subset.mpr inter_subset_left)) hWidth hDef hCols
  have hwJ : w ∉ J := fun h => hwS (mem_inter.mpr ⟨h, hwH⟩)
  have hSP : S ⊆ P := fun v hv => mem_erase.mpr ⟨fun h => hwS (h ▸ hv), hSH hv⟩
  let R := (J \ H).filter (Bare G a)
  have hEx := rank_twelve_regular_terminal_retained_exclusive ctx hH hAlpha haH hwH hwJ hReg hJ hLocal
    hJ11 hWidth (fun x hx => (hB x (mem_inter.mp hx).2).le) hRet hTotal
  refine ⟨S, ⟨hSP, J, a, haH, hB a haH, ha7, hJ, hLocal, hJ11, hWidth, rfl, hRet, hTotal⟩,
    fun h => haJ (mem_inter.mp h).1, R, ?_, hEx, hRet⟩
  exact fun l hl => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hl).1).2⟩

open Classical in
theorem rank_twelve_pure_probe_low_contact_cap
    {G : SimpleGraph (Fin 67)} {H P S : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hS : S ∈ oneLowerAProbe G H P) :
    ∀ l ∈ lows H, bareContacts G S l ≤ 2 := by
  obtain ⟨_, J, a, haH, _, _, hJ, hLocal, hJ11, hWidth, rfl, hRet, hTotal⟩ := hS
  intro l hl
  have hlH := (mem_sdiff.mp hl).2
  have hMono : bareContacts G (J ∩ H) l ≤ bareContacts G J l :=
    card_le_card (filter_subset_filter _ inter_subset_left)
  apply hMono.trans
  by_cases hlJ : l ∈ J
  · have he : J.filter (Bare G l) = ∅ := filter_eq_empty_iff.mpr fun x hx h => hJ hlJ hx h.1.ne h.1
    change (J.filter (Bare G l)).card ≤ 2
    simp [he]
  · exact rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess ctx hH hAlpha haH hJ hLocal
      hJ11 hWidth hRet hTotal (fun v hv => hB v (mem_inter.mp hv).2) hlJ (fun e => hlH (e ▸ haH))

#print axioms rank_twelve_eight_a_star_actual_probe
#print axioms rank_twelve_pure_probe_low_contact_cap
end Erdos151.Order67
