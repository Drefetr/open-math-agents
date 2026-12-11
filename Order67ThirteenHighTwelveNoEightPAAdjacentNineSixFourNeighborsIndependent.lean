import Order67ThirteenHighTwelveNoEightPAAdjacentNineSixCommonTerminal

/-! The four high neighbors outside an adjacent (9,6) pair are independent with P. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_p_a_adjacent_nine_six_four_neighbors_independent
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a q r : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) (hap : Bare G a p)
    (hqH : q ∈ H) (hq9 : bareDegree G q = 9) (hq6 : spokes G H q = 6)
    (hrH : r ∈ H) (hr9 : bareDegree G r = 9) (hr6 : spokes G H r = 6)
    (hqr : Bare G q r) :
    let Q := (bareRow G q ∩ H).erase r
    let R := (bareRow G r ∩ H).erase q
    (Q ∪ R).card = 4 ∧ G.IsIndepSet (insert p (Q ∪ R)) := by
  dsimp only
  let Q := (bareRow G q ∩ H).erase r
  let R := (bareRow G r ∩ H).erase q
  have hrq : Bare G r q := ⟨hqr.1.symm, fun ⟨t, hrt, hqt⟩ => hqr.2 ⟨t, hqt, hrt⟩⟩
  have hrRow : r ∈ bareRow G q ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hqr⟩,hrH⟩
  have hqRow : q ∈ bareRow G r ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hrq⟩,hqH⟩
  have hqCut := (bare_row_cut (G := G) (H := H) q).1
  have hrCut := (bare_row_cut (G := G) (H := H) r).1
  have hq3 : (bareRow G q ∩ H).card = 3 := by omega
  have hr3 : (bareRow G r ∩ H).card = 3 := by omega
  have hQ2 : Q.card = 2 := by rw [card_erase_of_mem hrRow, hq3]
  have hR2 : R.card = 2 := by rw [card_erase_of_mem hqRow, hr3]
  have hDisj : Disjoint Q R := by
    apply Finset.disjoint_left.mpr
    intro z hzQ hzR
    have hqz := (mem_filter.mp (mem_inter.mp (mem_erase.mp hzQ).2).1).2
    have hrz := (mem_filter.mp (mem_inter.mp (mem_erase.mp hzR).2).1).2
    exact hqr.2 ⟨z,hqz.1.symm,hrz.1.symm⟩
  have hFour : (Q ∪ R).card = 4 := by rw [card_union_of_disjoint hDisj, hQ2, hR2]
  obtain ⟨J,hJ,hLocal,hJ11,hWidth,hKeep,hRet,hTotal,hpJ,hqJ,hrJ,hQJ,hRJ⟩ :=
    rank_twelve_no_eight_p_a_adjacent_nine_six_common_terminal c hH hAlpha hSpokes
      hpH hp10 haH ha9 ha7 hap hqH hq9 hq6 hrH hr9 hr6 hqr
  have hSub : insert p (Q ∪ R) ⊆ J := by
    apply insert_subset hpJ
    exact union_subset hQJ hRJ
  refine ⟨hFour, ?_⟩
  intro u hu v hv huv
  have huF : u ∈ insert p (Q ∪ R) := by simpa [Q,R, and_comm, and_left_comm, and_assoc] using hu
  have hvF : v ∈ insert p (Q ∪ R) := by simpa [Q,R, and_comm, and_left_comm, and_assoc] using hv
  exact hJ (hSub huF) (hSub hvF) huv

#print axioms rank_twelve_no_eight_p_a_adjacent_nine_six_four_neighbors_independent
end Erdos151.Order67
