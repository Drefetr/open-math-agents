import Order67ThirteenHighElevenOneATerminal
import Order67ThirteenHighElevenOneNinePure
import Order67ThirteenHighElevenOneTenPure

/-! The tight six-high terminal uses only highs whose ordinary low edges are bare. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_a_terminal_low_purity
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hSp : ∀ x ∈ H, bareDegree G x = 10 → spokes G H x ≤ 5)
    (hJ11 : J.card = 11) (hS6 : (J ∩ H).card = 6)
    (hδ : sevenDeficit G H J ≤ 3 * (J ∩ isolates G H).card)
    (hP : ((J ∩ H).filter (fun x => bareDegree G x = 10)).card = (J ∩ isolates G H).card)
    (hRaw : (∑ x ∈ J, bareDegree G x) = 79) :
    ∀ x ∈ (J ∩ H) \ isolates G H, ∀ y ∉ H, G.Adj x y → Bare G x y := by
  let S := J ∩ H
  let U := isolates G H
  let k := (J ∩ U).card
  let P := S.filter (fun x => bareDegree G x = 10)
  let d := fun x => 7 - spokes G H x
  change S.card = 6 at hS6
  change P.card = k at hP
  change sevenDeficit G H J ≤ 3 * k at hδ
  have hk : k ≤ 1 := (card_le_card inter_subset_right).trans_eq hOne
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  let f := fun x => bareDegree G x + (if x ∈ U then 1 else 0)
  let g := fun x => 9 + (if x ∈ P then 1 else 0)
  have hPoint (x : Fin 67) (hx : x ∈ S) : f x ≤ g x := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have h8 := rank_eleven_isolated_high_grade_eight hIso hxU
      simp [f,g,hxU,h8]
    · by_cases hx10 : bareDegree G x = 10
      · have hxP : x ∈ P := mem_filter.mpr ⟨hx,hx10⟩
        simp [f,g,hxU,hxP,hx10]
      · have hxP : x ∉ P := fun h => hx10 (mem_filter.mp h).2
        have hMax := hGrade x hxH
        simp [f,g,hxU,hxP]
        omega
  have hF : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,mem_filter,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
  have hHi : 54 ≤ ∑ z ∈ S, bareDegree G z := by
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left,hRaw] at hSplit
    change _ + (∑ z ∈ S, bareDegree G z) = 79 at hSplit
    have hCard := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCard
    omega
  have hf : 54 + k ≤ ∑ z ∈ S, f z := by
    unfold f
    rw [sum_add_distrib,←sum_filter,hF,sum_const,smul_eq_mul,mul_one]
    exact Nat.add_le_add_right hHi k
  have hg : (∑ z ∈ S, g z) = 54 + k := by
    unfold g
    rw [sum_add_distrib,←sum_filter]
    have he : S.filter (fun x => x ∈ P) = P := by
      ext x
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨(mem_filter.mp h).1,h⟩⟩
    rw [he,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one,hS6,hP]
  intro x hx y hyH hxy
  obtain ⟨hxS,hxU⟩ := mem_sdiff.mp hx
  change x ∉ U at hxU
  have hxH := (mem_inter.mp hxS).2
  have hFE := sum_erase_add (f := f) S hxS
  have hGE := sum_erase_add (f := g) S hxS
  have hLE := sum_le_sum (s := S.erase x) (fun z hz => hPoint z (mem_of_mem_erase hz))
  have hPX := hPoint x hxS
  have hEqual : f x = g x := by omega
  have hDx := single_le_sum (s := S) (f := d) (fun _ _ => Nat.zero_le _) hxS
  change d x ≤ sevenDeficit G H J at hDx
  by_cases hxP : x ∈ P
  · have hx10 := (mem_filter.mp hxP).2
    have hs : 4 ≤ spokes G H x := by
      change 7 - spokes G H x ≤ sevenDeficit G H J at hDx
      omega
    exact rank_eleven_one_eight_ten_four_low_or_five_pure c hH hAlpha hOne hxH hx10
      hs hGrade hSp (Or.inl hyH) hxy
  · have hx9 : bareDegree G x = 9 := by simpa [f,g,hxU,hxP] using hEqual
    have hD2 (z : Fin 67) (hz : z ∈ P) : 2 ≤ d z := by
      have hs := hSp z (mem_inter.mp (mem_filter.mp hz).1).2 (mem_filter.mp hz).2
      change 2 ≤ 7 - spokes G H z
      omega
    have hDsum := sum_le_sum hD2
    rw [sum_const,smul_eq_mul,hP] at hDsum
    have hAdd := sum_le_sum_of_subset_of_nonneg (f := d)
      (insert_subset hxS (filter_subset _ _ : P ⊆ S)) (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert hxP] at hAdd
    change _ ≤ sevenDeficit G H J at hAdd
    have hs : 6 ≤ spokes G H x := by
      change 7 - spokes G H x ≤ _ at hDx
      change 7 - spokes G H x + _ ≤ _ at hAdd
      omega
    exact rank_eleven_one_eight_nine_six_or_seven_pure c hH hAlpha hOne hxH hx9 hs hGrade hSp y hxy

#print axioms rank_eleven_one_eight_a_terminal_low_purity
end Erdos151.Order67
