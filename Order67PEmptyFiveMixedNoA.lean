import Order67PEmptyFiveMixedAProfile

/-! A grade-(10,7) center is impossible when at least two eight-spoke hubs
have no bare high contact. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)
open ManyHigh (bareRow bare_row_cut)
open Classical

theorem noP_five_mixed_no_ten_seven_of_two_exceptional
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hMixed : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p)
    (hExceptional : ((H.filter fun y => spokes G H y = 8).filter
      fun y => bareDegree G y = 8).card ≥ 2)
    {a : Fin 67} (ha : a ∈ H) (ha7 : spokes G H a = 7)
    (ha10 : bareDegree G a = 10) : False := by
  obtain ⟨J, K, Y, hJ, hJ12, hWidth, hKdef, hK4, hYdef, hY3,
      hKExceptional, hY10, hY7, hSlack⟩ :=
    noP_five_mixed_A_terminal_profile hG hNo14 hH hLow hSpokes hAlpha hP hCount
      hMixed hExceptional ha ha7 ha10
  let U := H.filter fun y => spokes G H y = 8
  let E := U.filter fun y => bareDegree G y = 8
  have hUcard : U.card = 5 := by simpa [U] using hCount
  have hEcard : E.card ≥ 2 := by simpa [E, U] using hExceptional
  have hK : K = J ∩ U := by simpa [U] using hKdef
  have hInter : U ∩ J = K := by
    ext x
    simp [hK, U, and_comm]
  have hUmiss : (U \ J).card = 1 := by
    have hPart := card_sdiff_add_card_inter U J
    rw [hInter, hUcard, hK4] at hPart
    omega
  have hEJ : E ∩ J = K.filter fun y => bareDegree G y = 8 := by
    ext x
    simp only [mem_inter, mem_filter]
    simp [E, U, hK, and_assoc, and_left_comm, and_comm]
  have hEpart := card_sdiff_add_card_inter E J
  rw [hEJ] at hEpart
  have hEoutside : 0 < (E \ J).card := by omega
  obtain ⟨q, hq⟩ := card_pos.mp hEoutside
  have hqE := (mem_sdiff.mp hq).1
  have hqNotJ := (mem_sdiff.mp hq).2
  have hqU := (mem_filter.mp hqE).1
  have hqGrade := (mem_filter.mp hqE).2
  have hqH := (mem_filter.mp hqU).1
  have hq8 := (mem_filter.mp hqU).2
  have hqNeA : q ≠ a := by
    intro hqa
    subst q
    omega
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  have hCut2 := (bare_row_cut (G := G) (H := H) q).2
  change (bareRow G q ∩ H).card + spokes G H q = bareDegree G q at hCut
  change (bareRow G q ∩ H).card = bareContacts G H q at hCut2
  rw [hqGrade, hq8] at hCut
  have hNoContact : bareContacts G H q = 0 := by omega
  have hShortZero :
      (∑ y ∈ (H \ J).erase a,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) = 0 := by
    have h0 := hSlack
    change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J a +
      (∑ y ∈ (H \ J).erase a,
        (2 - bareContacts G (J ∩ H) y -
          (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))) + 8 ≤
      2 * K.card at h0
    rw [hK4] at h0
    omega
  have hqShortMem : q ∈ (H \ J).erase a :=
    mem_erase.mpr ⟨hqNeA, mem_sdiff.mpr ⟨hqH, hqNotJ⟩⟩
  have hqTerm : 2 - bareContacts G (J ∩ H) q - 1 = 0 := by
    have hs := single_le_sum (s := (H \ J).erase a)
      (f := fun y => 2 - bareContacts G (J ∩ H) y -
        (if y ∈ H.filter (fun z => spokes G H z = 8) then 1 else 0))
      (fun _ _ => Nat.zero_le _) hqShortMem
    rw [hShortZero, if_pos hqU] at hs
    exact Nat.eq_zero_of_le_zero hs
  have hSubset : (J ∩ H).filter (Bare G q) ⊆ H.filter (Bare G q) := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).2,
      (mem_filter.mp hx).2⟩
  have hContactLe := card_le_card hSubset
  change bareContacts G (J ∩ H) q ≤ bareContacts G H q at hContactLe
  rw [hNoContact] at hContactLe
  omega

#print axioms noP_five_mixed_no_ten_seven_of_two_exceptional
end Erdos151.Order67.ThirteenHighThirteen