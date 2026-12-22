import Order67ThirteenHighTwelvePhysicalMarkDrop
import Order67ThirteenHighTwelvePositiveProbeLows

/-! A common pair of marks cannot occur in a triple mask when zero-excess supports cover the highs. -/
namespace Erdos151.Order67.RankTwelveMask
open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)
open RankElevenLowIncidence (highMask)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem two_mark_low_has_no_third_of_support_cover {V : Type*} [DecidableEq V]
    {H M T : Finset V} (hT : T ⊆ H) (hTwo : 2 ≤ (T ∩ M).card)
    (hCover : ∀ z ∈ H, ∃ S : Finset V, M ⊆ S ∧ z ∈ S ∧ (T ∩ S).card ≤ 2) :
    T.card ≤ 2 := by
  obtain ⟨P,hP,hP2⟩ := exists_subset_card_eq hTwo
  have hPT : P ⊆ T := hP.trans inter_subset_left
  have hPM : P ⊆ M := hP.trans inter_subset_right
  have hAll : T ⊆ P := by
    intro z hz
    by_contra hAway
    obtain ⟨S,hMS,hzS,hSmall⟩ := hCover z (hT hz)
    have hp : insert z P ⊆ T ∩ S := insert_subset (mem_inter.mpr ⟨hz,hzS⟩)
      (fun y hy => mem_inter.mpr ⟨hPT hy,hMS (hPM hy)⟩)
    have hh := card_le_card hp
    rw [card_insert_of_notMem hAway,hP2] at hh
    omega
  exact (card_le_card hAll).trans_eq hP2

theorem physical_markdrop_contradicts_endpoint_cover {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hDrop : ∃ l ∈ lows H, 2 ≤ (highMask G H l ∩ H.filter (fun z => spokes G H z=8)).card ∧
      3 ≤ (highMask G H l).card)
    (hCover : ∀ z ∈ H, ∃ (I : Finset (Fin 67)) (e : Endpoint G H I) (S : Finset (Fin 67)),
      H.filter (fun y => spokes G H y=8) ⊆ S ∧ z ∈ S ∧ S ⊆ e.J ∩ H ∧ e.lowExcess=0) : False := by
  obtain ⟨l,hl,hTwo,hThree⟩ := hDrop
  have hT : highMask G H l ⊆ H := filter_subset _ _
  apply Nat.not_succ_le_self 2 (hThree.trans ?_)
  apply two_mark_low_has_no_third_of_support_cover hT hTwo
  intro z hz
  obtain ⟨I,e,S,hMS,hzS,hJ,hZero⟩ := hCover z hz
  have hEx := common_support_low_excess e hJ
  have ht := single_le_sum (s := lows H) (f := fun y => (highMask G H y ∩ S).card-2)
    (fun _ _ => Nat.zero_le _) hl
  exact ⟨S,hMS,hzS,by omega⟩

#print axioms two_mark_low_has_no_third_of_support_cover
#print axioms physical_markdrop_contradicts_endpoint_cover
end Erdos151.Order67.RankTwelveMask
