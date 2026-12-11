import Order67ThirteenHighTwelveNoPTenMixedOtherStarsDiscardedRound4
import Order67ThirteenHighTwelveNoPTenMixedLowOtherStarCapRound4
import Order67ThirteenHighTwelveNoPTenMixedSixByThreeSaturationRound4
/-! The six other-star highs exactly saturate the three discarded lows. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_other_stars_decompose_round4
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u p : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hP : eightTenHighs G H = ∅) (h10 : (H.filter fun x => spokes G H x = 8).card = 10)
    (huH : u ∈ H) (hu8 : spokes G H u = 8) (hpH : p ∈ H) (hp8 : spokes G H p ≠ 8)
    (hup : Bare G u p) :
    let U := H.filter (fun x => spokes G H x = 8)
    let X := H \ U
    let F := fun q => U.filter (Bare G q)
    let L := X.biUnion F
    let C := (lows H).filter (Bare G u)
    let Q := (X.erase p) ∪ (L \ F p)
    ∃ q ∈ X.erase p, ∃ r ∈ X.erase p, q ≠ r ∧
      Q = insert q (F q) ∪ insert r (F r) ∧ Q.card = 6 := by
  intro U X F L C Q
  have hStruct := rank_twelve_no_p_ten_mixed_high_structure_round4 ctx hH hAlpha hP h10
  change X.card = 3 ∧ _ at hStruct
  have hSix := rank_twelve_no_p_ten_mixed_six_leaves_round4 ctx hH hAlpha hP h10
  change L.card = 6 ∧ (U \ L).card = 4 ∧ (∀ r ∈ X, (F r).card = 2) ∧ _ at hSix
  have hpX : p ∈ X := mem_sdiff.mpr ⟨ hpH,fun h => hp8 (mem_filter.mp h).2⟩
  have hX2 : (X.erase p).card = 2 := by rw [card_erase_of_mem hpX,hStruct.1]
  obtain ⟨ q,r,hqr,hPair⟩ := card_eq_two.mp hX2
  have hqErase : q ∈ X.erase p := hPair.symm ▸ mem_insert_self q {r}
  have hrErase : r ∈ X.erase p := by rw [hPair]; simp
  have hqX := mem_of_mem_erase hqErase
  have hrX := mem_of_mem_erase hrErase
  have hqp := (mem_erase.mp hqErase).1
  have hrp := (mem_erase.mp hrErase).1
  have hqH := (mem_sdiff.mp hqX).1
  have hrH := (mem_sdiff.mp hrX).1
  have hq8 : spokes G H q ≠ 8 := fun he => (mem_sdiff.mp hqX).2 (mem_filter.mpr ⟨ hqH,he⟩)
  have hr8 : spokes G H r ≠ 8 := fun he => (mem_sdiff.mp hrX).2 (mem_filter.mpr ⟨ hrH,he⟩)
  have hFsub (z : Fin 67) (hz : z ∈ X) : F z ⊆ L := by
    intro t ht
    exact mem_biUnion.mpr ⟨ z,hz,ht⟩
  have hLsub : L ⊆ U := by
    intro t ht
    obtain ⟨ z,hz,htF⟩ := mem_biUnion.mp ht
    exact (mem_filter.mp htF).1
  have hOther : L \ F p = F q ∪ F r := by
    ext t
    constructor
    · intro ht
      have htL := (mem_sdiff.mp ht).1
      have htP := (mem_sdiff.mp ht).2
      obtain ⟨ z,hzX,htF⟩ := mem_biUnion.mp htL
      have hzp : z ≠ p := by intro he; subst z; exact htP htF
      have hzErase : z ∈ X.erase p := mem_erase.mpr ⟨ hzp,hzX⟩
      rw [hPair] at hzErase
      rcases mem_insert.mp hzErase with he | he
      · subst z; exact mem_union_left _ htF
      · have heq := mem_singleton.mp he
        subst z; exact mem_union_right _ htF
    · intro ht
      rcases mem_union.mp ht with htq | htr
      · have htL := hFsub q hqX htq
        have htP : t ∉ F p := by intro he; exact Finset.disjoint_left.mp (hSix.2.2.2 q hqX p hpX hqp) htq he
        exact mem_sdiff.mpr ⟨ htL,htP⟩
      · have htL := hFsub r hrX htr
        have htP : t ∉ F p := by intro he; exact Finset.disjoint_left.mp (hSix.2.2.2 r hrX p hpX hrp) htr he
        exact mem_sdiff.mpr ⟨ htL,htP⟩
  have hQeq : Q = insert q (F q) ∪ insert r (F r) := by
    ext t
    simp [Q,hPair,hOther,or_assoc,or_left_comm,or_comm]
  have hFpSub : F p ⊆ L := hFsub p hpX
  have hOther4 : (L \ F p).card = 4 := by
    have hh := card_sdiff_add_card_inter L (F p)
    rw [inter_eq_right.mpr hFpSub] at hh
    have hfp2 := hSix.2.2.1 p hpX
    omega
  have hCentersLeavesDis : Disjoint (X.erase p) (L \ F p) := by
    apply Finset.disjoint_left.mpr
    intro t htCenter htLeaf
    have htX := mem_of_mem_erase htCenter
    exact (mem_sdiff.mp htX).2 (hLsub (mem_sdiff.mp htLeaf).1)
  have hQ6 : Q.card = 6 := by
    change ((X.erase p) ∪ (L \ F p)).card = 6
    rw [card_union_of_disjoint hCentersLeavesDis,hX2,hOther4]
  exact ⟨q,hqErase,r,hrErase,hqr,hQeq,hQ6⟩

#print axioms rank_twelve_no_p_ten_mixed_other_stars_decompose_round4
end Erdos151.Order67
