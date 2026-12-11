import Order67ThirteenHighElevenZeroTwelveATerminal
import Order67ThirteenHighElevenZeroTenSixComplete
import Order67BareContactParity

/-! The sole exceptional high with a bare high neighbor has grade nine and five spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_zero_eights_twelve_a_exception
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0) (hz : z ∈ H)
    (hA : ∀ x ∈ H.erase z, bareDegree G x = 9 ∧ spokes G H x = 7)
    (hNot : ¬ (bareDegree G z = 9 ∧ spokes G H z = 7))
    (hN : 0 < bareContacts G H z) : bareDegree G z = 9 ∧ spokes G H z = 5 := by
  obtain ⟨u,hu⟩ := card_pos.mp hN
  obtain ⟨huH,hzu⟩ := mem_filter.mp hu
  have huA := hA u (mem_erase.mpr ⟨hzu.1.ne.symm,huH⟩)
  have huz : Bare G u z := ⟨hzu.1.symm,fun ⟨x,hxu,hxz⟩ => hzu.2 ⟨x,hxz,hxu⟩⟩
  obtain ⟨J,hJ,hJ11,_,hT6,_,hKeep,hRaw,hδ⟩ :=
    rank_eleven_zero_eights_twelve_a_terminal c hH hAlpha hZero huH huA.1 huA.2 hA
  have hzJ := hKeep (mem_filter.mpr ⟨hz,huz⟩)
  let S := J ∩ H
  have hzS : z ∈ S := mem_inter.mpr ⟨hzJ,hz⟩
  have hSp5 : 5 ≤ spokes G H z := by
    have hh := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hzS
    change 7 - spokes G H z ≤ sevenDeficit G H J at hh
    omega
  have hSp7 : spokes G H z ≤ 7 := by
    have hc := c.spokesCap z hz
    by_contra! h
    have hm : z ∈ isolates G H := mem_filter.mpr ⟨hz,by omega⟩
    rw [card_eq_zero.mp hZero] at hm
    exact notMem_empty _ hm
  have hB10 : bareDegree G z ≤ 10 := by
    have hb := (bare_degree_le_independence_number G z).trans_eq hAlpha
    by_contra! h
    have h11 : bareDegree G z = 11 := by omega
    have h4 := rank_eleven_zero_eights_grade_eleven_spokes_le_four c hH hAlpha hZero hz h11
    omega
  have hB9 : 9 ≤ bareDegree G z := by
    have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5)
      (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
    have hHi := sum_le_sum (s := S.erase z) (g := fun _ => 9)
      (fun x hx => (hA x (mem_erase.mpr ⟨(mem_erase.mp hx).1,(mem_inter.mp (mem_erase.mp hx).2).2⟩)).1.le)
    rw [sum_const,smul_eq_mul] at hLo hHi
    change S.card = 6 at hT6
    rw [card_erase_of_mem hzS,hT6] at hHi
    have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
    rw [sdiff_inter_self_left] at hPart
    change _ + (∑ x ∈ S, bareDegree G x) = _ at hPart
    have hAdd := sum_erase_add (f := bareDegree G) S hzS
    have hCard := card_sdiff_add_card_inter J H
    change (J \ H).card + S.card = J.card at hCard
    omega
  have hEven : Even (bareContacts G H z) := by
    have hc (x : Fin 67) (hx : x ∈ H.erase z) : bareContacts G H x = 2 := by
      obtain ⟨hb,hs⟩ := hA x hx
      obtain ⟨h,he⟩ := bare_row_cut (G := G) (H := H) x
      rw [he,hb,hs] at h
      omega
    have hSum : (∑ x ∈ H.erase z, bareContacts G H x) = 24 := by
      calc
        _ = ∑ _x ∈ H.erase z, (2 : ℕ) := sum_congr rfl hc
        _ = _ := by rw [sum_const,smul_eq_mul,card_erase_of_mem hz,hH]
    obtain ⟨k,hk⟩ := even_sum_bareContacts_self (G := G) H
    have hAdd := sum_erase_add (f := bareContacts G H) H hz
    refine ⟨k - 12,?_⟩
    omega
  obtain ⟨hCut,hEq⟩ := bare_row_cut (G := G) (H := H) z
  rw [hEq] at hCut
  obtain ⟨k,hk⟩ := hEven
  by_cases h10 : bareDegree G z = 10
  · have hGrade (x : Fin 67) (hx : x ∈ H) : bareDegree G x ≤ 10 := by
      by_cases h : x = z
      · subst x; exact hB10
      · exact (hA x (mem_erase.mpr ⟨h,hx⟩)).1.trans_le (by decide)
    have h6 := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hz h10
    have h5 : spokes G H z ≤ 5 := by
      by_contra! h
      exact rank_eleven_zero_eights_no_ten_six_of_grade_cap c hH hAlpha hZero hGrade hz h10 (by omega)
    omega
  · have h9 : bareDegree G z = 9 := by omega
    have h7 : spokes G H z ≠ 7 := fun h => hNot ⟨h9,h⟩
    exact ⟨h9,by omega⟩

#print axioms rank_eleven_zero_eights_twelve_a_exception
end Erdos151.Order67
