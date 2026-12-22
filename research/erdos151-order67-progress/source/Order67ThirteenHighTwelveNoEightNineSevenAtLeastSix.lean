import Order67ThirteenHighTwelveNoEightFiveAGeometry

/-! Five A highs need ten distinct high neighbors outside a set of eight. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_not_exactly_five_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7) :
    (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card ≠ 5 := by
  intro hA5
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let U := H \ A
  have hAsub : A ⊆ H := filter_subset _ _
  have hU8 : U.card = 8 := by
    change (H \ A).card = 8
    rw [card_sdiff_of_subset hAsub, hH, hA5]
  have hAind := rank_twelve_no_eight_five_a_independent c hH hAlpha hSpokes hA5
  have hArows : ∀ x ∈ A, bareContacts G U x = 2 := by
    intro x hx
    have hxType := (mem_filter.mp hx).2
    have hNone : bareContacts G A x = 0 := by
      unfold bareContacts
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      have hyA := (mem_filter.mp hy).1
      have hxy := (mem_filter.mp hy).2
      exact (hAind hx hyA hxy.1.ne) hxy.1
    have hPart := bareContacts_partition (G := G) (I := H) (H := A) x
    rw [inter_eq_right.mpr hAsub] at hPart
    change bareContacts G U x + bareContacts G A x = bareContacts G H x at hPart
    have hCut := (bare_row_cut (G := G) (H := H) x).1
    have hHigh : bareContacts G H x = (bareRow G x ∩ H).card := by
      unfold bareContacts bareRow
      congr 1
      ext y
      simp only [mem_filter, mem_inter, mem_univ, true_and]
      tauto
    omega
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h
    exact ⟨ h.1.symm, fun ⟨ z, hyz, hxz ⟩ => h.2 ⟨ z, hxz, hyz ⟩ ⟩
  have hUrows : ∀ z ∈ U, bareContacts G A z ≤ 1 := by
    intro z hz
    unfold bareContacts
    apply card_le_one.mpr
    intro x hx y hy
    have hxA := (mem_filter.mp hx).1
    have hzX := (mem_filter.mp hx).2
    have hyA := (mem_filter.mp hy).1
    have hzY := (mem_filter.mp hy).2
    by_contra hxy
    exact rank_twelve_no_eight_five_a_no_shared_high_bare_neighbor c hH hAlpha hSpokes hA5
      hxA hyA hxy (mem_sdiff.mp hz).1 (hSym z x hzX) (hSym z y hzY)
  have hUpper := sum_le_sum hUrows
  rw [sum_const, smul_eq_mul, mul_one] at hUpper
  change A.card = 5 at hA5
  have hSum : (∑ x ∈ A, bareContacts G U x) = 10 := by
    calc
      _ = ∑ _x ∈ A, (2 : Nat) := sum_congr rfl hArows
      _ = 10 := by simp [hA5]
  rw [sum_bareContacts_comm A U] at hSum
  omega

open Classical in
theorem rank_twelve_no_eight_nine_seven_at_least_six
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    6 ≤ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card := by
  have h5 := rank_twelve_no_eight_nine_seven_at_least_five c hH hAlpha hSpokes hvH hv9 hv7
  have hn := rank_twelve_no_eight_not_exactly_five_a c hH hAlpha hSpokes
  omega

#print axioms rank_twelve_no_eight_not_exactly_five_a
#print axioms rank_twelve_no_eight_nine_seven_at_least_six
end Erdos151.Order67
