import Order67ThirteenHighElevenMultipleHubFourFourExclusiveD
import Order67ThirteenHighElevenMultipleHubAllDImpossible
/-! The two-four-spoke configuration forces an impossible all-D row. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open Classical in
theorem rank_eleven_two_hubs_four_four_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hM2 : (H.filter (fun x => bareDegree G x = 11)).card = 2)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp4 : spokes G H p = 4)
    (hqH : q ∈ H) (hq11 : bareDegree G q = 11) (hq4 : spokes G H q = 4)
    (hpq : p ≠ q) : False := by
  obtain ⟨hC5,s,hs,hs10,hs6⟩ := rank_eleven_two_hubs_four_four_profile c hH hAlpha hM2 hpH hp11 hp4 hqH hq11 hq4 hpq
  have hsH := (mem_filter.mp (mem_filter.mp hs).1).1
  have hps := (mem_filter.mp (mem_filter.mp hs).1).2
  have hqs := (mem_filter.mp hs).2
  have hsp : Bare G s p := ⟨hps.1.symm, fun ⟨z,hzs,hzp⟩ => hps.2 ⟨z,hzp,hzs⟩⟩
  have hsq : Bare G s q := ⟨hqs.1.symm, fun ⟨z,hzs,hzq⟩ => hqs.2 ⟨z,hzq,hzs⟩⟩
  obtain ⟨x,y,hxy,hUxy,hx10,hx6,hy9,hy7⟩ := rank_eleven_four_four_common_D_row_types
    c hH hAlpha hM2 hpH hp11 hp4 hqH hq11 hq4 hpq hsH hs10 hs6 hsp hsq
  let A := bareRow G s
  let U := (A ∩ H) \ ({p,q} : Finset (Fin 67))
  change U = {x,y} at hUxy
  have hxU : x ∈ U := by rw [hUxy]; simp
  have hyU : y ∈ U := by rw [hUxy]; simp
  have hxA := (mem_inter.mp (mem_sdiff.mp hxU).1).1
  have hyA := (mem_inter.mp (mem_sdiff.mp hyU).1).1
  have hxH := (mem_inter.mp (mem_sdiff.mp hxU).1).2
  have hxp : x ≠ p := by intro he; apply (mem_sdiff.mp hxU).2; simp [he]
  have hxq : x ≠ q := by intro he; apply (mem_sdiff.mp hxU).2; simp [he]
  have hxSp : x ∉ H.filter (Bare G p) := fun h => hsp.2 ⟨x,(mem_filter.mp hxA).2.1.symm,(mem_filter.mp h).2.1.symm⟩
  have hxSq : x ∉ H.filter (Bare G q) := fun h => hsq.2 ⟨x,(mem_filter.mp hxA).2.1.symm,(mem_filter.mp h).2.1.symm⟩
  have hAind : G.IsIndepSet A := TwelveHighUpper.bare_row_independent s
  have hCeq : (H.filter (Bare G q)).filter (Bare G p) = (H.filter (Bare G p)).filter (Bare G q) := by
    ext z; simp [and_assoc,and_left_comm,and_comm]
  have hC5' : ((H.filter (Bare G q)).filter (Bare G p)).card = 5 := by rw [hCeq]; exact hC5
  have hs' : s ∈ (H.filter (Bare G q)).filter (Bare G p) := by rw [hCeq]; exact hs
  have hAll (z : Fin 67) (hz : z ∈ H.filter (Bare G x)) : bareDegree G z = 10 ∧ spokes G H z = 6 := by
    have hzH := (mem_filter.mp hz).1
    have hxz := (mem_filter.mp hz).2
    have hzx : Bare G z x := ⟨hxz.1.symm, fun ⟨w,hwz,hwx⟩ => hxz.2 ⟨w,hwx,hwz⟩⟩
    have hzp : z ≠ p := by
      intro he
      subst z
      exact hxSp (mem_filter.mpr ⟨hxH,hzx⟩)
    have hzq : z ≠ q := by
      intro he
      subst z
      exact hxSq (mem_filter.mpr ⟨hxH,hzx⟩)
    have hzUnion : z ∈ H.filter (Bare G p) ∨ z ∈ H.filter (Bare G q) := by
      by_contra hn
      push_neg at hn
      have hsz := rank_eleven_four_four_common_D_sees_external c hH hAlpha hpH hp11 hp4 hqH hq11 hq4 hpq hs hs10 hs6 hC5 hzH hzp hzq hn.1 hn.2
      have hzU : z ∈ U := by
        refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsz⟩,hzH⟩,?_⟩
        simp [hzp,hzq]
      rw [hUxy] at hzU
      simp only [mem_insert,mem_singleton] at hzU
      rcases hzU with he | he
      · subst z
        exact hxz.1.ne rfl
      · subst z
        exact hAind hxA hyA hxy hxz.1
    by_cases hzS : z ∈ H.filter (Bare G p)
    · by_cases hzT : z ∈ H.filter (Bare G q)
      · have hzType := rank_eleven_four_hub_saturated_row_types c hH hAlpha hpH hp11 hp4 hqH hq11 hpq hC5 z hzS
        rcases hzType with hzA | hzD
        · have hpz := (mem_filter.mp hzS).2
          have hqz := (mem_filter.mp hzT).2
          have hzp' : Bare G z p := ⟨hpz.1.symm, fun ⟨w,hwz,hwp⟩ => hpz.2 ⟨w,hwp,hwz⟩⟩
          have hzq' : Bare G z q := ⟨hqz.1.symm, fun ⟨w,hwz,hwq⟩ => hqz.2 ⟨w,hwq,hwz⟩⟩
          let Z := H.filter (Bare G z)
          have hpZ : p ∈ Z := mem_filter.mpr ⟨hpH,hzp'⟩
          have hqZ : q ∈ Z := mem_filter.mpr ⟨hqH,hzq'⟩
          have hPairZ : ({p,q} : Finset (Fin 67)) ⊆ Z := by simp [insert_subset_iff,hpZ,hqZ]
          have hZ2 : Z.card = 2 := by
            have hh := (bare_row_cut (G := G) (H := H) z).1
            have he : bareRow G z ∩ H = Z := by ext w; simp [bareRow,Z,and_comm]
            rw [he,hzA.1,hzA.2] at hh
            omega
          have hZpair : Z = {p,q} := by
            apply (eq_of_subset_of_card_le hPairZ ?_).symm
            simp [hpq,hZ2]
          have hxZ : x ∈ Z := mem_filter.mpr ⟨hxH,hzx⟩
          rw [hZpair] at hxZ
          simp [hxp,hxq] at hxZ
        · exact hzD
      · exact rank_eleven_four_four_exclusive_spoke_D c hH hAlpha hM2 hpH hp11 hp4 hqH hq11 hq4 hpq hC5 hs hs10 hs6 hzS hzT
    · have hzT := hzUnion.resolve_left hzS
      exact rank_eleven_four_four_exclusive_spoke_D c hH hAlpha hM2 hqH hq11 hq4 hpH hp11 hp4 (Ne.symm hpq) hC5' hs' hs10 hs6 hzT hzS
  exact rank_eleven_ten_six_not_all_high_spokes_ten_six c hH hAlpha hxH hx10 hx6 hAll
#print axioms rank_eleven_two_hubs_four_four_impossible
end Erdos151.Order67
