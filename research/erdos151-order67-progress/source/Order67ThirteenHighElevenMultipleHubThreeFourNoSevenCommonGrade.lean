import Order67ThirteenHighElevenMultipleHubThreeFourNoSevenCoverage
/-! Common spokes in the saturated overlap have bare degree eight. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_two_hubs_three_four_no_seven_common_grade_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
        (hpq : p ≠ q)
    (hNo7 : ∀ s ∈ (H.filter (Bare G p)).filter (Bare G q), spokes G H s ≠ 7) (hs : s ∈ (H.filter (Bare G p)).filter (Bare G q)) :
    bareDegree G s = 8 := by
  let S := H.filter (Bare G p)
  let T := H.filter (Bare G q)
  let C := S.filter (Bare G q)
  let Z := H.filter (Bare G s)
  change s ∈ C at hs
  have hsS := (mem_filter.mp hs).1
  have hsq := (mem_filter.mp hs).2
  have hsH := (mem_filter.mp hsS).1
  have hps := (mem_filter.mp hsS).2
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨z,hzs,hzp⟩ => hps.2 ⟨z,hzp,hzs⟩⟩
  have hsq' : Bare G s q := ⟨hsq.1.symm, fun ⟨z,hzs,hzq⟩ => hsq.2 ⟨z,hzq,hzs⟩⟩
  have hSat := rank_eleven_two_hubs_three_four_no_seven_overlap_saturation c hH hAlpha hM2 hpH hp11 hp3 hqH hq11 hq4 hpq hNo7
  have hsDef : 7 - spokes G H s = 1 := hSat.2.2.2 s hs
  have hs6 : spokes G H s = 6 := by omega
  have hCover := rank_eleven_two_hubs_three_four_no_seven_coverage c hH hAlpha hM2 hpH hp11 hp3 hqH hq11 hq4 hpq hNo7
  change S ∪ T = H \ {p,q} at hCover
  have hZsub : Z ⊆ ({p,q} : Finset (Fin 67)) := by
    intro x hx
    have hxH := (mem_filter.mp hx).1
    have hsx := (mem_filter.mp hx).2
    by_contra hnot
    have hxout : x ∈ H \ ({p,q} : Finset (Fin 67)) := mem_sdiff.mpr ⟨hxH,hnot⟩
    rw [← hCover] at hxout
    rcases mem_union.mp hxout with hxS | hxT
    · have hpx := (mem_filter.mp hxS).2
      exact hsp.2 ⟨x,hsx.1.symm,hpx.1.symm⟩
    · have hqx := (mem_filter.mp hxT).2
      exact hsq'.2 ⟨x,hsx.1.symm,hqx.1.symm⟩
  have hZcard : Z.card = 2 := by
    have hpZ : p ∈ Z := mem_filter.mpr ⟨hpH,hsp⟩
    have hqZ : q ∈ Z := mem_filter.mpr ⟨hqH,hsq'⟩
    have hPair : ({p,q} : Finset (Fin 67)) ⊆ Z := by simp [insert_subset_iff,hpZ,hqZ]
    have he : Z = {p,q} := Subset.antisymm hZsub hPair
    rw [he]
    simp [hpq]
  have hCut := (bare_row_cut (G := G) (H := H) s).1
  have hEq : bareRow G s ∩ H = Z := by ext x; simp [bareRow,Z,and_comm]
  rw [hEq,hZcard,hs6] at hCut
  omega
#print axioms rank_eleven_two_hubs_three_four_no_seven_common_grade_eight
end Erdos151.Order67
