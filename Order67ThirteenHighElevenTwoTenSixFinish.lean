import Order67ThirteenHighElevenTwoTenSixSaturated
import Order67BareFourRegularEleven

/-! The two-isolate (10,6) class would induce an impossible four-regular bare graph. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_two_eights_no_ten_six_of_grade_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2) (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (huH : u ∈ H) (hu10 : bareDegree G u = 10) (hu6 : spokes G H u = 6) : False := by
  let U := isolates G H
  let V := H \ U
  let R := fun x => H.filter (Bare G x)
  have hV : V.card = 11 := by rw [card_sdiff_of_subset isolates_subset,hH,hTwo]
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have hSym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hzb,hza⟩ => h.2 ⟨z,hza,hzb⟩⟩
  have hR (x : Fin 67) (hx : x ∈ H) : V.filter (Bare G x) = R x := by
    ext y
    simp only [V,R,mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,fun hy => hIso y hy x hx h.2.1.symm⟩,h.2⟩⟩
  obtain ⟨_,_,_,hRows,hCross⟩ := rank_eleven_two_eights_ten_six_saturated_successor
    c hH hAlpha hTwo hGrade huH hu10 hu6
  have hAll (x : Fin 67) (hx : x ∈ V) : bareDegree G x = 10 ∧ spokes G H x = 6 := by
    by_cases hxu : x = u
    · exact hxu.symm ▸ ⟨hu10,hu6⟩
    by_cases hxR : x ∈ R u
    · exact hRows x hxR
    have hxZ : x ∈ (V \ R u).erase u := mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hx,hxR⟩⟩
    have h2 : 2 ≤ bareContacts G (R u) x := hCross x hxZ
    obtain ⟨y,hy⟩ := card_pos.mp (show 0 < bareContacts G (R u) x by omega)
    obtain ⟨hyR,hxy⟩ := mem_filter.mp hy
    obtain ⟨hy10,hy6⟩ := hRows y hyR
    have hyH := (mem_filter.mp hyR).1
    obtain ⟨_,_,_,hType,_⟩ := rank_eleven_two_eights_ten_six_saturated_successor
      c hH hAlpha hTwo hGrade hyH hy10 hy6
    exact hType x (mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hSym hxy⟩)
  apply bare_four_regular_eleven_impossible hV
  · intro x hx
    obtain ⟨hx10,hx6⟩ := hAll x hx
    have hCut := bareContacts_partition (G := G) (I := univ) (H := H) x
    rw [univ_inter] at hCut
    change spokes G H x + bareContacts G H x = bareDegree G x at hCut
    change (V.filter (Bare G x)).card = 4
    rw [hR x (mem_sdiff.mp hx).1]
    change bareContacts G H x = 4
    omega
  · intro x hx y hy hxy hn
    obtain ⟨hx10,hx6⟩ := hAll x hx
    obtain ⟨_,_,_,_,hCross'⟩ := rank_eleven_two_eights_ten_six_saturated_successor
      c hH hAlpha hTwo hGrade (mem_sdiff.mp hx).1 hx10 hx6
    rw [hR x (mem_sdiff.mp hx).1]
    exact hCross' y (mem_erase.mpr ⟨hxy.symm,mem_sdiff.mpr ⟨hy,fun he => hn (mem_filter.mp he).2⟩⟩)

#print axioms rank_eleven_two_eights_no_ten_six_of_grade_cap
end Erdos151.Order67
