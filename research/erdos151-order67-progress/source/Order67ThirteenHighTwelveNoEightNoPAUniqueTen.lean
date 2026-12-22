import Order67ThirteenHighTwelveNoEightAGradeTenAtLeastSeven

/-! If no P meets A, a P is joined to all five other non-A highs and is unique. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_seven_a_grade_ten_no_a_high_row
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hNo : ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G p x) :
    bareRow G p ∩ H = (H \ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))).erase p := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G p ∩ H
  let U := (H \ A).erase p
  have hA7 : A.card = 7 := rank_twelve_no_eight_a_grade_ten_no_a_neighbor_forces_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7 hNo
  have h5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hB5 : B.card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    change B.card + spokes G H p = bareDegree G p at hc
    omega
  have hpNotA : p ∉ A := by intro hpA; have := (mem_filter.mp hpA).2.1; omega
  have hpOut : p ∈ H \ A := mem_sdiff.mpr ⟨hpH, hpNotA⟩
  have hAsub : A ⊆ H := filter_subset _ _
  have hU5 : U.card = 5 := by
    change ((H \ A).erase p).card = 5
    rw [card_erase_of_mem hpOut, card_sdiff_of_subset hAsub, hH, hA7]
  have hBsub : B ⊆ U := by
    intro x hx
    have hxBare := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    exact mem_erase.mpr ⟨hxBare.1.ne.symm, mem_sdiff.mpr ⟨hxH, fun hxA => (hNo x hxA) hxBare⟩⟩
  change B = U
  exact eq_of_subset_of_card_le hBsub (by omega)

open Classical in
theorem rank_twelve_no_eight_no_p_a_edges_unique_grade_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hNo : ∀ t ∈ H, bareDegree G t = 10 →
      ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G t x) : p = r := by
  by_contra hpr
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let U := (H \ A).erase p
  have hpRow := rank_twelve_no_eight_seven_a_grade_ten_no_a_high_row c hH hAlpha hSpokes
    hpH hp10 hvH hv9 hv7 (hNo p hpH hp10)
  have hrRow := rank_twelve_no_eight_seven_a_grade_ten_no_a_high_row c hH hAlpha hSpokes
    hrH hr10 hvH hv9 hv7 (hNo r hrH hr10)
  change bareRow G p ∩ H = U at hpRow
  have hrNotA : r ∉ A := by intro hrA; have := (mem_filter.mp hrA).2.1; omega
  have hrU : r ∈ U := mem_erase.mpr ⟨Ne.symm hpr, mem_sdiff.mpr ⟨hrH, hrNotA⟩⟩
  have hprBare : Bare G p r := (mem_filter.mp (mem_inter.mp (hpRow.symm ▸ hrU)).1).2
  have hA7 : A.card = 7 := rank_twelve_no_eight_a_grade_ten_no_a_neighbor_forces_seven c hH hAlpha hSpokes
    hpH hp10 hvH hv9 hv7 (hNo p hpH hp10)
  have hpNotA : p ∉ A := by intro hpA; have := (mem_filter.mp hpA).2.1; omega
  have hpOut : p ∈ H \ A := mem_sdiff.mpr ⟨hpH, hpNotA⟩
  have hU5 : U.card = 5 := by
    change ((H \ A).erase p).card = 5
    rw [card_erase_of_mem hpOut, card_sdiff_of_subset (filter_subset _ _), hH, hA7]
  have hNon : (U.erase r).Nonempty := card_pos.mp (by rw [card_erase_of_mem hrU, hU5]; omega)
  obtain ⟨z, hz⟩ := hNon
  have hzr : z ≠ r := (mem_erase.mp hz).1
  have hzU := (mem_erase.mp hz).2
  have hzp : z ≠ p := (mem_erase.mp hzU).1
  have hzOut := (mem_erase.mp hzU).2
  have hpz : Bare G p z := (mem_filter.mp (mem_inter.mp (hpRow.symm ▸ hzU)).1).2
  have hzR : z ∈ (H \ A).erase r := mem_erase.mpr ⟨hzr, hzOut⟩
  have hrz : Bare G r z := (mem_filter.mp (mem_inter.mp (hrRow.symm ▸ hzR)).1).2
  exact hprBare.2 ⟨z, hpz.1.symm, hrz.1.symm⟩

#print axioms rank_twelve_no_eight_seven_a_grade_ten_no_a_high_row
#print axioms rank_twelve_no_eight_no_p_a_edges_unique_grade_ten
end Erdos151.Order67
