import Order67ThirteenHighTwelveNoEightThreePAOmittedTenNoA

/-! The exceptional exterior ten and the singleton both miss the A anchor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_three_p_a_omitted_ten_misses_anchor
    {G : SimpleGraph (Fin 67)} {H T I : Finset (Fin 67)} {a u w x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hTH : T ⊆ H) (hT4 : T.card = 4) (haT : a ∈ T) (huT : u ∈ T) (huI : u ∉ I)
    (hua : u ≠ a)
    (hwU : w ∈ H \ T) (hwCross : bareContacts G T w = 1)
    (hCross : ∀ z ∈ H \ T, z ≠ w → bareContacts G T z = 2)
    (haTwo : bareContacts G (H \ T) a = 2)
    (hI : G.IsIndepSet I) (hI12 : I.card = 12) (hSelected : I ∩ T ⊆ ({a} : Finset (Fin 67)))
    (hxU : x ∈ H \ T) (hx10 : bareDegree G x = 10) : ¬ Bare G x a := by
  intro hxA
  let U := H \ T
  let S := I ∩ H
  let A := U.filter (Bare G a)
  have haFew : bareContacts G U a ≤ 2 := by change bareContacts G U a = 2 at haTwo; omega
  have hxI := rank_twelve_three_p_a_no_selected_exterior_ten c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haFew hI hI12 hSelected hxU hx10
  have hSat := rank_twelve_three_p_a_omitted_ten_saturation c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10
  have haI := rank_twelve_three_p_a_omitted_ten_omits_anchor c hH hAlpha hSpokes
    hTH hT4 haT huT huI hwU hwCross hCross haTwo hI hI12 hSelected hxU hx10
  have huH := hTH huT
  have haH := hTH haT
  have hDelta := hSat.2.2.2.2.2.1
  change (∑ z ∈ S, (7 - spokes G H z)) = 2 at hDelta
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ huH, huI ⟩)
  change effective G I + bareContacts G (I \ H) u + spokeDeficit G H I + markedShortage G H I u ≤
    5 * I.card + 2 * H.card + S.card at hBudget
  have hDef : spokeDeficit G H I = S.card + ∑ z ∈ S, (7 - spokes G H z) := by
    unfold spokeDeficit
    change (∑ z ∈ S, (8 - spokes G H z)) = _
    calc
      _ = ∑ z ∈ S, (1 + (7 - spokes G H z)) := by
        apply sum_congr rfl
        intro z hz
        have hs := hSpokes z (mem_inter.mp hz).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hDef, hI12, hH, hDelta] at hBudget
  have hShort : markedShortage G H I u = 0 := by omega
  have hTerm := single_le_sum (s := (H \ I).erase u) (f := fun z => 2 - bareContacts G S z)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ Ne.symm hua, mem_sdiff.mpr ⟨ haH, haI ⟩ ⟩)
  change 2 - bareContacts G S a ≤ markedShortage G H I u at hTerm
  rw [hShort] at hTerm
  have hLower : 2 ≤ bareContacts G S a := by omega
  have hTnone : I ∩ T = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro z hz
    have hzA := hSelected hz
    simp only [mem_singleton] at hzA
    subst z
    exact haI (mem_inter.mp hz).1
  have hSsub : S ⊆ U := by
    intro z hz
    have hzI := (mem_inter.mp hz).1
    have hzH := (mem_inter.mp hz).2
    have hzT : z ∉ T := by
      intro hzT
      have hzEmpty : z ∈ I ∩ T := mem_inter.mpr ⟨ hzI, hzT ⟩
      rw [hTnone] at hzEmpty
      simpa using hzEmpty
    exact mem_sdiff.mpr ⟨ hzH, hzT ⟩
  have hSym : ∀ z t, Bare G z t → Bare G t z := by
    intro z t h
    exact ⟨ h.1.symm, fun ⟨ r, htr, hzr ⟩ => h.2 ⟨ r, hzr, htr ⟩ ⟩
  have hxArow : x ∈ A := mem_filter.mpr ⟨ hxU, hSym x a hxA ⟩
  have hSub : S.filter (Bare G a) ⊆ A.erase x := by
    intro z hz
    have hzS := (mem_filter.mp hz).1
    have haz := (mem_filter.mp hz).2
    have hzx : z ≠ x := by
      intro he
      subst z
      exact hxI (mem_inter.mp hzS).1
    exact mem_erase.mpr ⟨ hzx, mem_filter.mpr ⟨ hSsub hzS, haz ⟩ ⟩
  have hUpper := card_le_card hSub
  rw [card_erase_of_mem hxArow] at hUpper
  have hA2 : A.card = 2 := haTwo
  change bareContacts G S a ≤ A.card - 1 at hUpper
  omega

#print axioms rank_twelve_three_p_a_omitted_ten_misses_anchor
end Erdos151.Order67
