import Order67ThirteenHighTwelveNoPTenMixedOtherStarsSaturatedFullRound4
import Order67ThirteenHighTwelveNoPTenMixedOtherStarsDecomposeRound4
import Order67ThirteenHighTwelveNoPTenMixedDiscardedCentersTogetherRound4
/-! Each mixed terminal has a unique discarded low seeing both other centers. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (eightTenHighs)
open Classical in
theorem rank_twelve_no_p_ten_mixed_unique_center_low_round4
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
    ∃ J : Finset (Fin 67), ∃ q ∈ X.erase p, ∃ r ∈ X.erase p, ∃ z ∈ C \ J,
      q ≠ r ∧ Q = insert q (F q) ∪ insert r (F r) ∧
      G.IsIndepSet J ∧ J.card = 12 ∧ J ∩ X = {p} ∧ (J ∩ U).card = 6 ∧
      (C \ J).card = 3 ∧ L \ F p ⊆ J ∩ U ∧
      (∀ y, y ∉ J → y ≠ u → bareContacts G J y ≤ 2) ∧
      (∀ l ∈ C \ J, bareContacts G Q l = 2) ∧
      (∀ t ∈ Q, bareContacts G (C \ J) t = 1) ∧
      Bare G q z ∧ Bare G r z ∧
      (∀ l ∈ C \ J, l ≠ z → ¬ Bare G q l ∧ ¬ Bare G r l) := by
  intro U X F L C Q
  obtain ⟨ q,hq,r,hr,hqr,hQeq,hQ6⟩ :=
    rank_twelve_no_p_ten_mixed_other_stars_decompose_round4 ctx hH hAlpha hP h10 huH hu8 hpH hp8 hup
  obtain ⟨ J,hJ,hJ12,hJX,hJ6,hD3,hSel,hNoEx,hSatLow,hSatHigh⟩ :=
    rank_twelve_no_p_ten_mixed_other_stars_saturated_full_round4 ctx hH hAlpha hP h10 huH hu8 hpH hp8 hup
  change Q = insert q (F q) ∪ insert r (F r) at hQeq
  let D := C \ J
  have hqX := mem_of_mem_erase hq
  have hrX := mem_of_mem_erase hr
  have hqp := (mem_erase.mp hq).1
  have hrp := (mem_erase.mp hr).1
  have hqH := (mem_sdiff.mp hqX).1
  have hrH := (mem_sdiff.mp hrX).1
  have hq8 : spokes G H q ≠ 8 := fun he => (mem_sdiff.mp hqX).2 (mem_filter.mpr ⟨ hqH,he⟩)
  have hr8 : spokes G H r ≠ 8 := fun he => (mem_sdiff.mp hrX).2 (mem_filter.mpr ⟨ hrH,he⟩)
  have hqQ : q ∈ Q := by rw [hQeq]; simp
  let B := D.filter (Bare G q)
  have hB1 : B.card = 1 := hSatHigh q hqQ
  obtain ⟨ z,hB⟩ := card_eq_one.mp hB1
  have hzB : z ∈ B := by rw [hB]; simp
  have hzD := (mem_filter.mp hzB).1
  have hqz := (mem_filter.mp hzB).2
  have hTogether (l : Fin 67) (hlD : l ∈ D) : Bare G q l ↔ Bare G r l := by
    have hlC := (mem_sdiff.mp hlD).1
    have hlH : l ∉ H := (mem_sdiff.mp (mem_filter.mp hlC).1).2
    have hul := (mem_filter.mp hlC).2
    have hh := hSatLow l hlD
    change bareContacts G Q l = 2 at hh
    rw [hQeq] at hh
    exact rank_twelve_no_p_ten_mixed_discarded_centers_together_round4 ctx hH hAlpha hP h10
      hpH hp8 hqH hq8 hrH hr8 (Ne.symm hqp) (Ne.symm hrp) hqr huH hu8 hup hlH hul hh
  have hrz := (hTogether z hzD).mp hqz
  have hOthers (l : Fin 67) (hlD : l ∈ D) (hlz : l ≠ z) : ¬ Bare G q l ∧ ¬ Bare G r l := by
    have hnq : ¬ Bare G q l := by
      intro hql
      have hlB : l ∈ B := mem_filter.mpr ⟨ hlD,hql⟩
      rw [hB] at hlB
      exact hlz (mem_singleton.mp hlB)
    exact ⟨ hnq,fun hrl => hnq ((hTogether l hlD).mpr hrl)⟩
  exact ⟨ J,q,hq,r,hr,z,hzD,hqr,hQeq,hJ,hJ12,hJX,hJ6,hD3,hSel,hNoEx,hSatLow,hSatHigh,hqz,hrz,hOthers⟩
#print axioms rank_twelve_no_p_ten_mixed_unique_center_low_round4
end Erdos151.Order67
