import Order67ThirteenHighTwelveNoEightNineSixSuccessorDichotomy

/-! The low-ten configuration supplies the D probe's exact high-neighbor grade sum. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_low_ten_d_high_row_sum
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v d : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) (hp4 : spokes G H p ≤ 4)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hd : d ∈ (H \ (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7))).erase p) :
    (∑ z ∈ bareRow G d ∩ H, bareDegree G z) = 28 := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  let S := (H \ A).erase p
  let B := bareRow G d ∩ H
  let T := B.erase p
  have hRow := rank_twelve_no_eight_low_ten_six_a_high_row c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7
  change bareRow G p ∩ H = S ∧ G.IsIndepSet S at hRow
  have hdS : d ∈ S := hd
  have hdH : d ∈ H := (mem_sdiff.mp (mem_erase.mp hdS).2).1
  have hdType := rank_twelve_no_eight_low_ten_six_a_outside_all_d c hH hAlpha hSpokes hpH hp10 hp4 hvH hv9 hv7 d hdS
  have hpBare : Bare G p d := (mem_filter.mp (mem_inter.mp (hRow.1.symm ▸ hdS)).1).2
  have hdBare : Bare G d p := ⟨hpBare.1.symm, fun ⟨r, hdr, hpr⟩ => hpBare.2 ⟨r, hpr, hdr⟩⟩
  have hpB : p ∈ B := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hdBare⟩, hpH⟩
  have hB3 : B.card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) d).1
    change B.card + spokes G H d = bareDegree G d at hc
    omega
  have hT2 : T.card = 2 := by
    change (B.erase p).card = 2
    rw [card_erase_of_mem hpB, hB3]
  have hTtype : ∀ z ∈ T, bareDegree G z = 9 := by
    intro z hz
    have hzB := (mem_erase.mp hz).2
    have hzp := (mem_erase.mp hz).1
    have hzH := (mem_inter.mp hzB).2
    have hdz := (mem_filter.mp (mem_inter.mp hzB).1).2
    have hzA : z ∈ A := by
      by_contra hzNot
      have hzS : z ∈ S := mem_erase.mpr ⟨hzp, mem_sdiff.mpr ⟨hzH, hzNot⟩⟩
      exact (hRow.2 hdS hzS hdz.1.ne) hdz.1
    exact (mem_filter.mp hzA).2.1
  have hTsum : (∑ z ∈ T, bareDegree G z) = 18 := by
    rw [sum_congr rfl (fun z hz => hTtype z hz), sum_const, smul_eq_mul, hT2]
  have hInsert : insert p T = B := insert_erase hpB
  change (∑ z ∈ B, bareDegree G z) = 28
  have hpT : p ∉ T := by simp [T]
  rw [← hInsert, sum_insert hpT, hp10, hTsum]

#print axioms rank_twelve_no_eight_low_ten_d_high_row_sum
end Erdos151.Order67
