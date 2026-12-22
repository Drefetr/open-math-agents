import Order67ThirteenHighElevenTwoAStart

/-! Nonisolated selected rows in a tight (9,7) terminal have types (10,5) and (9,7). -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_two_eights_a_selected_types
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hJ11 : J.card = 11) (hJ6 : (J ∩ H).card = 6)
    (hJ2 : (J ∩ isolates G H).card = 2) (hδ : sevenDeficit G H J = 4)
    (hP2 : ((J ∩ H).filter fun x => bareDegree G x = 10).card = 2)
    (hRaw : (∑ x ∈ J, bareDegree G x) = 79) :
    let U := isolates G H
    let S := J ∩ H
    let P := S.filter fun x => bareDegree G x = 10
    (∀ x ∈ P, x ∉ U ∧ spokes G H x = 5) ∧
      ∀ x ∈ (S \ U) \ P, bareDegree G x = 9 ∧ spokes G H x = 7 := by
  intro U S P
  let V := J ∩ U
  let d := fun x : Fin 67 => 7 - spokes G H x
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  obtain ⟨hGrade,hTen⟩ := rank_eleven_two_eights_grade_caps c hH hAlpha hTwo
  have hPS : P ⊆ S := filter_subset _ _
  have hPU (x : Fin 67) (hx : x ∈ P) : x ∉ U := by
    intro h
    have h8 := rank_eleven_isolated_high_grade_eight hIso h
    have h10 := (mem_filter.mp hx).2
    omega
  have hD2 (x : Fin 67) (hx : x ∈ P) : 2 ≤ d x := by
    obtain ⟨hxS,hx10⟩ := mem_filter.mp hx
    have := hTen x (mem_inter.mp hxS).2 hx10
    change 2 ≤ 7 - spokes G H x
    omega
  have hDP : 4 ≤ ∑ x ∈ P, d x := by
    have hh := sum_le_sum (s := P) (f := fun _ => 2) hD2
    rw [sum_const,smul_eq_mul,show P.card = 2 from hP2] at hh
    exact hh
  have hDPart := sum_sdiff (f := d) hPS
  change (∑ x ∈ S \ P, d x) + (∑ x ∈ P, d x) = sevenDeficit G H J at hDPart
  have hDP4 : (∑ x ∈ P, d x) = 4 := by omega
  have hDZero : (∑ x ∈ S \ P, d x) = 0 := by omega
  have hP5 (x : Fin 67) (hx : x ∈ P) : spokes G H x = 5 := by
    have hh := sum_le_sum (s := P.erase x) (f := fun _ => 2) (fun y hy => hD2 y (mem_erase.mp hy).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,show P.card = 2 from hP2] at hh
    have hAdd := sum_erase_add P d hx
    have hd : d x = 2 := by have := hD2 x hx; omega
    change 7 - spokes G H x = 2 at hd
    omega
  let R := (S \ U) \ P
  have hSU : S ∩ U = V := by
    ext x
    simp only [S,V,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
  have hSubP : P ⊆ S \ U := fun x hx => mem_sdiff.mpr ⟨hPS hx,hPU x hx⟩
  have hR2 : R.card = 2 := by
    have hCard := card_sdiff_add_card_inter S U
    rw [hSU,show V.card = 2 from hJ2,show S.card = 6 from hJ6] at hCard
    change ((S \ U) \ P).card = 2
    rw [card_sdiff_of_subset hSubP,show P.card = 2 from hP2]
    omega
  have hR7 (x : Fin 67) (hx : x ∈ R) : spokes G H x = 7 := by
    obtain ⟨⟨hxS,hxU⟩,hxP⟩ := (mem_sdiff.mp hx).imp_left mem_sdiff.mp
    have h8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨(mem_inter.mp hxS).2,h⟩)
    have hs := c.spokesCap x (mem_inter.mp hxS).2
    have hh := single_le_sum (s := S \ P) (f := d) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨hxS,hxP⟩)
    change 7 - spokes G H x ≤ _ at hh
    omega
  have hRC (x : Fin 67) (hx : x ∈ R) : bareDegree G x ≤ 9 := by
    have hxS := (mem_sdiff.mp (mem_sdiff.mp hx).1).1
    have hg := hGrade x (mem_inter.mp hxS).2
    have hn : bareDegree G x ≠ 10 := fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨hxS,h⟩)
    omega
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5)
    (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hCut := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hCut
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = _ at hCut
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCards
  have hS6 : S.card = 6 := hJ6
  have hHi54 : 54 ≤ ∑ x ∈ S, bareDegree G x := by omega
  have hV16 : (∑ x ∈ V, bareDegree G x) = 16 := by
    calc
      _ = ∑ _x ∈ V, (8 : ℕ) := sum_congr rfl fun x hx =>
        rank_eleven_isolated_high_grade_eight hIso (mem_inter.mp hx).2
      _ = 16 := by rw [sum_const,smul_eq_mul,show V.card = 2 from hJ2]
  have hP20 : (∑ x ∈ P, bareDegree G x) = 20 := by
    calc
      _ = ∑ _x ∈ P, (10 : ℕ) := sum_congr rfl fun x hx => (mem_filter.mp hx).2
      _ = 20 := by rw [sum_const,smul_eq_mul,show P.card = 2 from hP2]
  have hVS : V ⊆ S := hSU ▸ inter_subset_left
  have hFirst := sum_sdiff (f := bareDegree G) hVS
  have he : S \ V = S \ U := by rw [←hSU]; ext x; simp
  rw [he,hV16] at hFirst
  have hNext := sum_sdiff (f := bareDegree G) hSubP
  change (∑ x ∈ R, bareDegree G x) + (∑ x ∈ P, bareDegree G x) = _ at hNext
  rw [hP20] at hNext
  have hR18 : 18 ≤ ∑ x ∈ R, bareDegree G x := by omega
  refine ⟨fun x hx => ⟨hPU x hx,hP5 x hx⟩,?_⟩
  intro x hx
  have hxR : x ∈ R := hx
  have hh := sum_le_sum (s := R.erase x) (g := fun _ => 9) (fun y hy => hRC y (mem_erase.mp hy).2)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hxR,hR2] at hh
  have hAdd := sum_erase_add R (bareDegree G) hxR
  have hC := hRC x hxR
  exact ⟨by omega,hR7 x hxR⟩

#print axioms rank_eleven_two_eights_a_selected_types
end Erdos151.Order67
