import Order67ThirteenHighTwelveSevenAStarRichRows
import Order67ThirteenHighTwelveRegularExclusiveRows
import Order67ThirteenHighTwelveRegularHubZeroLows

/-! Seven seven-spoke highs and a five-mark hub require at least fifty-six lows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (exclusiveLows)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_seven_a_no_four_spoke
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hwH : w ∈ H) (hw4 : spokes G H w = 4)
    (hA7 : (H.filter (fun v => spokes G H v = 7)).card = 7) : False := by
  let P := H.erase w
  let A := H.filter (fun v => spokes G H v = 7)
  let M := H.filter (fun v => spokes G H v = 6)
  obtain ⟨hM5, hPart, hMW, hReg⟩ := rank_twelve_no_eight_all_nine_seven_a_four_spoke_star ctx hH hAlpha hSp hB hwH hw4 hA7
  change M.card = 5 at hM5
  change P = A ∪ M at hPart
  change H.filter (Bare G w) = M at hMW
  change ∀ v ∈ P, bareContacts G P v = 2 at hReg
  change A.card = 7 at hA7
  obtain ⟨S, hSP, hSI, hS6, F, hF3, hCover, hSep, hShape⟩ :=
    rank_twelve_seven_a_star_four_cycles ctx hH hAlpha hSp hB hwH hw4 hA7
  change F.biUnion id = P at hCover
  change ∀ C ∈ F, C.card = 4 ∧ ∀ u ∈ C, ∀ v ∈ P, Bare G u v → v ∈ C at hShape
  have hAP : A ⊆ P := fun v hv => hPart.symm ▸ mem_union_left _ hv
  have hMP : M ⊆ P := fun v hv => hPart.symm ▸ mem_union_right _ hv
  have hMI (v : Fin 67) (hv : v ∈ M) (u : Fin 67) (hu : u ∈ M) : ¬ Bare G v u :=
    fun h => h.2 ⟨w, (mem_filter.mp (hMW.symm ▸ hv)).2.1, (mem_filter.mp (hMW.symm ▸ hu)).2.1⟩
  have hM6 (v : Fin 67) (hv : v ∈ M) : spokes G H v = 6 := (mem_filter.mp hv).2
  have hC2 (C : Finset (Fin 67)) (hC : C ∈ F) : (C ∩ M).card ≤ 2 := by
    have hCP : C ⊆ P := fun v hv => hCover ▸ mem_biUnion.mpr ⟨C, hC, hv⟩
    have h := regular_closed_bare_independent_cap hReg hCP (hShape C hC).2 hMI
    have he := (hShape C hC).1
    omega
  let D := (F.filter (fun C => (C ∩ M).card = 2)).biUnion (fun C => C ∩ M)
  obtain ⟨_, hDM, hD4⟩ := three_components_five_marks_rich hF3 hCover hSep hMP hM5 hC2
  change D ⊆ M at hDM
  change 4 ≤ D.card at hD4
  have hOmitHub (J : Finset (Fin 67)) (_ : J ⊆ H) (_ : G.IsIndepSet J) (_ : J.card = 6)
      (hDef : (∑ v ∈ J, (7 - spokes G H v)) ≤ 2) (_ : ∀ v ∈ H \ J, bareContacts G J v ≤ 2) : w ∉ J := by
    intro h
    have h := single_le_sum (s := J) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) h
    omega
  have hARows (a : Fin 67) (ha : a ∈ A) : ∃ R : Finset (Fin 67), R ⊆ lows H ∧
      R ⊆ exclusiveLows G P a ∧ 5 ≤ R.card := by
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨_, _, _, R, hR⟩ := rank_twelve_eight_a_star_actual_probe ctx hH hAlpha hSp hB hwH haH ha7 hReg hOmitHub
    exact ⟨R, hR⟩
  obtain ⟨E, hE, hECount, hEPos⟩ := exclusive_low_rows_incidence hAP hARows
  obtain ⟨Z, hZ, hZ5, hZero⟩ := rank_twelve_regular_hub_five_zero_lows ctx hH hAlpha hSp
    (fun v hv => (hB v hv).le) hwH (by omega : 2 ≤ 7 - spokes G H w) hReg
  have hDRows (d : Fin 67) (hd : d ∈ D) : ∃ R ⊆ lows H, 4 ≤ R.card ∧
      ∀ l ∈ R, Bare G d l ∧ ∀ q ∈ M, Bare G q l → q = d :=
    rank_twelve_seven_a_star_rich_rows ctx hH hAlpha hSp hB hwH hw4 hM5 hMW hM6 hReg
      hSP hSI hS6 hF3 hCover hSep hShape hd
  let R (d : Fin 67) := if hd : d ∈ D then Classical.choose (hDRows d hd) else ∅
  have hR (d : Fin 67) (hd : d ∈ D) : R d ⊆ lows H ∧ 4 ≤ (R d).card ∧
      ∀ l ∈ R d, Bare G d l ∧ ∀ q ∈ M, Bare G q l → q = d := by
    simpa only [R, dif_pos hd] using Classical.choose_spec (hDRows d hd)
  have hRSep : (D : Set (Fin 67)).PairwiseDisjoint R := by
    intro d hd e he hne
    exact disjoint_left.mpr fun l hl hr => hne.symm (((hR d hd).2.2 l hl).2 e (hDM he) ((hR e he).2.2 l hr).1)
  let U := D.biUnion R
  have hU : U ⊆ lows H := fun l hl => by
    obtain ⟨d, hd, hld⟩ := mem_biUnion.mp hl
    exact (hR d hd).1 hld
  have hU16 : 16 ≤ U.card := by
    have h := sum_le_sum (s := D) (f := fun _ => (4 : ℕ)) (g := fun d => (R d).card)
      (fun d hd => (hR d hd).2.1)
    rw [sum_const, smul_eq_mul, ← card_biUnion hRSep] at h
    change D.card * 4 ≤ U.card at h
    omega
  have hEU : Disjoint E U := disjoint_left.mpr fun l he hu => by
    obtain ⟨d, hd, hld⟩ := mem_biUnion.mp hu
    obtain ⟨a, ha⟩ := card_pos.mp (hEPos l he)
    obtain ⟨haA, hla⟩ := mem_filter.mp ha
    have hne : a ≠ d := by
      have ha7 := (mem_filter.mp haA).2
      have hd6 := hM6 d (hDM hd)
      exact fun h => by rw [h] at ha7; omega
    have hs : ({a,d} : Finset _) ⊆ P.filter (Bare G l) := insert_subset
      (mem_filter.mpr ⟨hAP haA, hla⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨hMP (hDM hd), flipBare ((hR d hd).2.2 l hld).1⟩))
    have h := card_le_card hs
    rw [card_pair hne] at h
    have hc := (mem_filter.mp (hE he)).2
    change 2 ≤ bareContacts G P l at h
    omega
  have hEZ : Disjoint E Z := disjoint_left.mpr fun l he hz => by
    have hp := (mem_filter.mp (hE he)).2
    have h0 := hZero l hz
    change bareContacts G P l = 0 at h0
    omega
  have hUZ : Disjoint U Z := disjoint_left.mpr fun l hu hz => by
    obtain ⟨d, hd, hld⟩ := mem_biUnion.mp hu
    have hp : 0 < bareContacts G P l := card_pos.mpr
      ⟨d, mem_filter.mpr ⟨hMP (hDM hd), flipBare ((hR d hd).2.2 l hld).1⟩⟩
    have h0 := hZero l hz
    change bareContacts G P l = 0 at h0
    omega
  have hc := card_le_card (union_subset (union_subset (hE.trans (filter_subset _ _)) hU) hZ)
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hEZ, hUZ⟩), card_union_of_disjoint hEU] at hc
  have h54 : (lows H).card = 54 := by simp [lows, card_sdiff_of_subset (subset_univ H), hH]
  omega

#print axioms rank_twelve_no_eight_all_nine_seven_a_no_four_spoke
end Erdos151.Order67
