import Order67ThirteenHighTwelveNoEightAllNineRetainedCost
import Order67ThirteenHighTwelveNoEightNoTenOneLowerRegular

/-! Pure-grade A probes give a six-vertex high support with every outside column bounded by two. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_pure_probe
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (haH : a ∈ H) (ha7 : spokes G H a = 7) :
    ∃ S : Finset (Fin 67), S ⊆ H ∧ G.IsIndepSet S ∧ S.card = 6 ∧ a ∉ S ∧ H.filter (Bare G a) ⊆ S ∧
      (∑ v ∈ S, (7 - spokes G H v)) ≤ 2 ∧ ∀ v ∈ H \ S, bareContacts G S v ≤ 2 := by
  obtain ⟨J, hJ, hLocal, hJ11, hJ6, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp haH (hB a haH) ha7
  let S := J ∩ H
  have hSH : S ⊆ H := inter_subset_right
  have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
  refine ⟨S, hSH, hJ.mono (coe_subset.mpr inter_subset_left), hJ6, fun h => haJ (mem_inter.mp h).1,
    ?_, rank_twelve_eleven_retaining_five_deficit_le_two ctx hH hAlpha hSp haH hJ hJ11 hRet, ?_⟩
  · intro v hv
    obtain ⟨hvH, hav⟩ := mem_filter.mp hv
    exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hav⟩, hvH⟩), hvH⟩
  · intro v hv
    obtain ⟨hvH, hvS⟩ := mem_sdiff.mp hv
    by_cases he : v = a
    · subst v
      have hc := (bare_row_cut (G := G) (H := H) a).1
      rw [(bare_row_cut (G := G) (H := H) a).2, hB a haH, ha7] at hc
      have h := card_le_card (filter_subset_filter (Bare G a) hSH)
      change bareContacts G S a ≤ bareContacts G H a at h
      omega
    · have hvJ : v ∉ J := fun h => hvS (mem_inter.mpr ⟨h, hvH⟩)
      have hc := rank_twelve_no_eight_a_terminal_pure_highs_no_extra_excess ctx hH hAlpha haH hJ hLocal
        hJ11 hJ6 hRet hTotal (fun x hx => (hB x (mem_inter.mp hx).2).le) hvJ he
      exact (card_le_card (filter_subset_filter _ (inter_subset_left : S ⊆ J))).trans hc

#print axioms rank_twelve_no_eight_all_nine_pure_probe
end Erdos151.Order67
