import Order67ThirteenHighTwelveNoEightThreePAExceptionSingletonMissesA

/-! The omitted exceptional ten is the only exterior vertex of degree ten. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_three_p_a_exception_unique_exterior_ten
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a u w x y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hT4 : T.card = 4) (haT : a ∈ T) (huT : u ∈ T) (huI : u ∉ I)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haTwo : bareContacts G (H \ T) a = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hxU : x ∈ H \ T) (hx10 : bareDegree G x = 10)
    (hyU : y ∈ H \ T) (hyx : y ≠ x) : bareDegree G y ≤ 9 := by
  let U := H \ T
  let O := U \ I
  have haFew : bareContacts G U a ≤ 2 := by change bareContacts G U a = 2 at haTwo; omega
  have hxI := rank_twelve_three_p_a_no_selected_exterior_ten c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haFew hI hI12 hSelected hxU hx10
  have haI := rank_twelve_three_p_a_omitted_ten_omits_anchor c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10
  have hO := rank_twelve_three_p_a_maximum_omitted_sharp c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haFew hI hI12 hSelected
  change O.card ≤ if a ∈ I then 2 else 1 at hO
  simp only [haI, if_false] at hO
  have hxO : x ∈ O := mem_sdiff.mpr ⟨ hxU, hxI ⟩
  have hEq : ({x} : Finset (Fin 67)) = O :=
    eq_of_subset_of_card_le (singleton_subset_iff.mpr hxO) (by simp; omega)
  have hyI : y ∈ I := by
    by_contra hyI
    have hyO : y ∈ O := mem_sdiff.mpr ⟨ hyU, hyI ⟩
    have hyMem : y ∈ ({x} : Finset (Fin 67)) := hEq.symm ▸ hyO
    exact hyx (by simpa using hyMem)
  have hyH := (mem_sdiff.mp hyU).1
  have hb := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hyH
  by_contra! hn
  have hy10 : bareDegree G y = 10 := by omega
  exact (rank_twelve_three_p_a_no_selected_exterior_ten c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haFew hI hI12 hSelected hyU hy10) hyI

#print axioms rank_twelve_three_p_a_exception_unique_exterior_ten
end Erdos151.Order67
