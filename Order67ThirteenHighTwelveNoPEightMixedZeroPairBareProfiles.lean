import Order67ThirteenHighTwelveNoPEightMixedZeroPairBareDoubleExcess
import Order67ThirteenHighTwelveNoPEightMixedZeroPairBareSingleExcess
import Order67ThirteenHighTwelveNoPEightMixedZeroPairDoubleGrade
import Order67ThirteenHighTwelveNoPTenMixedNineSevenPureRound4

/-! The bare-single edge forces pure grade nine at each exterior center. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_zero_pair_bare_profiles {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {d e : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h8 : (H.filter fun x => spokes G H x = 8).card = 8)
    (hI0 : (noPEightIsolates G H).card = 0) (hM0 : (noPEightPairMembers G H).card = 0) (hde : Bare G d e) :
    let U := H.filter fun x => spokes G H x = 8
    let X := H \ U
    let L := noPMixedLeaves G H
    let D := X.filter fun q => (L q).card = 2
    d ∈ X → e ∈ X → (L d).card = 1 → (L e).card = 1 → D.card = 3 →
    (∀ q ∈ X, q ≠ d → q ≠ e → (L q).card = 2) →
    (∀ q ∈ X, bareDegree G q = 9 ∧ spokes G H q = 7) ∧ (∀ q ∈ H, bareDegree G q = 9 ∧ PureAt G q) ∧
    (∀ p ∈ X, (L p).card = 1 → ∀ u ∈ L p, ∀ K : EightMixedProbe G H u p, (K.anchors ∩ U).card = 5) := by
  intro U X L D hd he hd1 he1 hD3 hD
  have hDX : D ⊆ X := filter_subset _ _
  have hCount (q : Fin 67) (hq : q ∈ D) : (L q).card = 2 := (mem_filter.mp hq).2
  have hLow (p u : Fin 67) (hp : p ∈ X) (hu : u ∈ L p) (K : EightMixedProbe G H u p) :
      ∀ l ∉ H, bareContacts G K.anchors l ≤ 2 := by
    obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hp
    obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
    have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
    have hup : Bare G u p := flipBare (mem_filter.mp hu).2
    by_cases hpd : p = d
    · subst p
      exact K.zero_pair_bare_singles_single_no_low_excess ctx hH hAlpha hP h8 hI0 hM0 hu hd1 hde hd he he1 hD
    · by_cases hpe : p = e
      · subst p
        exact K.zero_pair_bare_singles_single_no_low_excess ctx hH hAlpha hP h8 hI0 hM0 hu he1 (flipBare hde)
          he hd hd1 (fun q hq hqe hqd => hD q hq hqd hqe)
      · exact K.zero_pair_bare_singles_double_no_low_excess ctx hH hAlpha hP h8 huH hu8 hpH hp8 hup
          (hD p hp hpd hpe) hde hd he hd1 he1 hD
  have hProbes (p : Fin 67) (hp : p ∈ D) (u : Fin 67) (hu : u ∈ L p) : ∃ K : EightMixedProbe G H u p,
      (D.erase p).biUnion L ⊆ K.anchors ∧ ∀ l ∉ H, bareContacts G K.anchors l ≤ 2 := by
    have hpX := hDX hp
    obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 hpX hu
    obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hpX
    obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
    have hp8 : spokes G H p ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
    refine ⟨K,?_,hLow p u hpX hu K⟩
    intro y hy
    obtain ⟨q,hq,hy⟩ := mem_biUnion.mp hy
    have hqD := mem_of_mem_erase hq
    exact K.zero_pair_double_keeps_other_doubles ctx hH hAlpha hP h8 hM0 huH hu8 hpH hp8
      (flipBare (mem_filter.mp hu).2) (hCount p hp) q (hDX hqD) (mem_erase.mp hq).1 (hCount q hqD) hy
  have hTriples (p : Fin 67) (hp : p ∈ D) (u : Fin 67) (hu : u ∈ L p) :
      ∃ l ∉ H, Bare G l u ∧ ∀ q ∈ D, bareContacts G (L q) l = 1 :=
    rank_twelve_double_leaf_triple_exists ctx hH hAlpha hP hI0 hDX hD3 hCount hProbes hp hu
  have hFive (p : Fin 67) (hp : p ∈ X) (hp1 : (L p).card = 1) (u : Fin 67) (hu : u ∈ L p)
      (K : EightMixedProbe G H u p) : (K.anchors ∩ U).card = 5 :=
    K.single_five_of_double_triples ctx hH hAlpha hP h8 hI0 hM0 hu hp1 hD3 (hLow p u hp hu K)
      hp hDX hCount hTriples
  have hSingleType (p : Fin 67) (hp : p ∈ X) (hp1 : (L p).card = 1) :
      bareDegree G p = 9 ∧ spokes G H p = 7 := by
    obtain ⟨u,hu⟩ := card_pos.mp (by rw [hp1]; decide : 0 < (L p).card)
    obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 hp hu
    exact K.five_center_grade ctx hH hAlpha hP h8 (mem_sdiff.mp hp).1 (flipBare (mem_filter.mp hu).2)
      (hFive p hp hp1 u hu K) p (mem_inter.mpr ⟨K.center_selected,hp⟩)
  have hdType := hSingleType d hd hd1
  have heType := hSingleType e he he1
  have hType (p : Fin 67) (hp : p ∈ X) : bareDegree G p = 9 ∧ spokes G H p = 7 := by
    by_cases h : p = d
    · exact h.symm ▸ hdType
    by_cases h' : p = e
    · exact h'.symm ▸ heType
    have hp2 := hD p hp h h'
    obtain ⟨u,hu⟩ := card_pos.mp (by rw [hp2]; decide : 0 < (L p).card)
    obtain ⟨K⟩ := rank_twelve_no_p_eight_probe_at_leaf ctx hH hAlpha hP h8 hp hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_filter.mp hu).1
    exact K.zero_pair_double_grade_of_single_rows ctx hH hAlpha hP h8 huH hu8 (flipBare (mem_filter.mp hu).2)
      hde hdType heType hp hd he hp2 hd1 he1
  have hNine (p : Fin 67) (hp : p ∈ H) : bareDegree G p = 9 := by
    by_cases h : p ∈ U
    · exact (rank_twelve_no_p_eight_regular_of_no_isolate ctx hH hAlpha hP hI0 hp (mem_filter.mp h).2).1
    · exact (hType p (mem_sdiff.mpr ⟨hp,h⟩)).1
  refine ⟨hType,?_,hFive⟩
  intro p hp
  by_cases h : p ∈ U
  · exact ⟨hNine p hp,(rank_twelve_no_p_eight_regular_of_no_isolate ctx hH hAlpha hP hI0 hp (mem_filter.mp h).2).2.1⟩
  · exact ⟨hNine p hp,rank_twelve_no_p_ten_mixed_nine_seven_pure_round4 ctx hAlpha (fun q hq => (hNine q hq).le)
      (hNine p hp) (hType p (mem_sdiff.mpr ⟨hp,h⟩)).2⟩

#print axioms rank_twelve_zero_pair_bare_profiles
end Erdos151.Order67
