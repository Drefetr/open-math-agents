import Order67ThirteenHighTwelveNoEightThreePAOmittedTenMissesA

/-! In the exceptional omitted-ten case, the singleton also misses A. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_three_p_a_exception_singleton_misses_anchor
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a u w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hT4 : T.card = 4) (haT : a ∈ T) (huT : u ∈ T) (huI : u ∉ I) (hua : u ≠ a)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haTwo : bareContacts G (H \ T) a = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hxU : x ∈ H \ T) (hx10 : bareDegree G x = 10) : ¬ Bare G a w := by
  let U := H \ T
  let N := U.filter (Bare G x)
  let M := N.erase w
  let A := U.filter (Bare G a)
  have hSat := rank_twelve_three_p_a_omitted_ten_saturation c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10
  have hxNe := hSat.1
  have hwBare := hSat.2.2.1
  have hN3 : N.card = 3 := hSat.2.2.2.1
  have hwN : w ∈ N := mem_filter.mpr ⟨ hwU, hwBare ⟩
  have hM2 : M.card = 2 := by
    change (N.erase w).card = 2
    rw [card_erase_of_mem hwN, hN3]
  have hxMiss := rank_twelve_three_p_a_omitted_ten_misses_anchor c hH hAlpha hSpokes
    hTH hT4 haT huT huI hua hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10
  have hSym : ∀ z t, Bare G z t → Bare G t z := by
    intro z t h
    exact ⟨ h.1.symm, fun ⟨ r, htr, hzr ⟩ => h.2 ⟨ r, hzr, htr ⟩ ⟩
  have hSub : M ⊆ A := by
    intro y hy
    have hyNe := ne_of_mem_erase hy
    have hyN := mem_of_mem_erase hy
    have hyU := (mem_filter.mp hyN).1
    have hxy := (mem_filter.mp hyN).2
    have hya := rank_twelve_three_p_complementary_pair_sees_missed_anchor hT4 haT
      (hCross x hxU hxNe) (hCross y hyU hyNe) hxMiss hxy
    exact mem_filter.mpr ⟨ hyU, hSym y a hya ⟩
  have hA2 : A.card = 2 := haTwo
  have hEq : M = A := eq_of_subset_of_card_le hSub (by omega)
  intro haw
  have hwA : w ∈ A := mem_filter.mpr ⟨ hwU, haw ⟩
  have hwM : w ∈ M := hEq.symm ▸ hwA
  exact (ne_of_mem_erase hwM) rfl

#print axioms rank_twelve_three_p_a_exception_singleton_misses_anchor
end Erdos151.Order67
