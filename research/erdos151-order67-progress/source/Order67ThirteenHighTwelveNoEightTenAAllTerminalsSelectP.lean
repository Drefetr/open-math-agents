import Order67ThirteenHighTwelveNoEightTenAInactiveGrade

/-! At ten A, every A terminal selects the unique P. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_ten_a_every_terminal_selects_p
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p q r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hqp : q ≠ p)
    (hqNotA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hrH : r ∈ H) (hrp : r ≠ p) (hrq : r ≠ q)
    (hrNotA : r ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hJ11 : J.card = 11)
    (hWidth : (J ∩ H).card = 6) (hRet : 5 ≤ bareContacts G (J \ H) v)
    (hTotal : 7 ≤ bareContacts G J v) : p ∈ J := by
  by_contra hpJ
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let T := J ∩ H
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hAsub : A ⊆ H := filter_subset _ _
  have hA10' : A.card = 10 := hA10
  have hOut3 : (H \ A).card = 3 := by rw [card_sdiff_of_subset hAsub, hH, hA10']
  have hTripleSub : ({p,q,r} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with hx | hx | hx
    . subst x; exact mem_sdiff.mpr ⟨hpH, hpNotA⟩
    . subst x; exact mem_sdiff.mpr ⟨hqH, hqNotA⟩
    . subst x; exact mem_sdiff.mpr ⟨hrH, hrNotA⟩
  have hTriple3 : ({p,q,r} : Finset (Fin 67)).card = 3 := by simp [Ne.symm hqp, Ne.symm hrp, Ne.symm hrq]
  have hOut : H \ A = {p,q,r} := (eq_of_subset_of_card_le hTripleSub (by omega)).symm
  have hInactive := rank_twelve_no_eight_ten_a_external_highs_inactive c hH hAlpha hSpokes hA10
    hpH hp10 hqH hqp hqNotA hrH hrp hrq hrNotA hvH hv9 hv7
  have hqGrade := rank_twelve_no_eight_ten_a_inactive_non_p_grade_le_eight c hH hAlpha hSpokes hA10
    hpH hp10 hqH hqp hqNotA hrH hrp hrq hrNotA hvH hv9 hv7 hInactive.1
  have hrGrade := rank_twelve_no_eight_ten_a_inactive_non_p_grade_le_eight c hH hAlpha hSpokes hA10
    hpH hp10 hrH hrp hrNotA hqH hqp (Ne.symm hrq) hqNotA hvH hv9 hv7 hInactive.2
  have hqJ : q ∉ J := by
    intro hqJ
    exact hpJ (rank_twelve_no_eight_ten_a_selected_low_grade_forces_p c hH hAlpha hSpokes hA10
      hpH hp10 hvH hv9 hv7 hqH hqGrade hqJ hJ hLocal hJ11 hWidth hRet hTotal)
  have hrJ : r ∉ J := by
    intro hrJ
    exact hpJ (rank_twelve_no_eight_ten_a_selected_low_grade_forces_p c hH hAlpha hSpokes hA10
      hpH hp10 hvH hv9 hv7 hrH hrGrade hrJ hJ hLocal hJ11 hWidth hRet hTotal)
  have hTsub : T ⊆ A := by
    intro x hx
    have hxJ := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    by_contra hxA
    have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
    rw [hOut] at hxOut
    simp only [mem_insert, mem_singleton] at hxOut
    rcases hxOut with he | he | he
    . exact hpJ (he ▸ hxJ)
    . exact hqJ (he ▸ hxJ)
    . exact hrJ (he ▸ hxJ)
  have hZero (z : Fin 67) (hz : ∀ x ∈ A, ¬ Bare G x z) : bareContacts G T z = 0 := by
    change (T.filter (Bare G z)).card = 0
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hxA := hTsub (mem_filter.mp hx).1
    have hzx := (mem_filter.mp hx).2
    have hxz : Bare G x z := ⟨hzx.1.symm, fun ⟨w, hxw, hzw⟩ => hzx.2 ⟨w, hzw, hxw⟩⟩
    exact (hz x hxA) hxz
  have hqZero := hZero q hInactive.1
  have hrZero := hZero r hInactive.2
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hqv : q ≠ v := by intro he; subst q; exact hqNotA (mem_filter.mpr ⟨hvH, hv9, hv7⟩)
  have hrv : r ≠ v := by intro he; subst r; exact hrNotA (mem_filter.mpr ⟨hvH, hv9, hv7⟩)
  have hPair := sum_le_sum_of_subset_of_nonneg (s := ({q,r} : Finset (Fin 67)))
    (t := (H \ J).erase v) (f := fun z => 2 - bareContacts G T z)
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
        . exact mem_erase.mpr ⟨hqv, mem_sdiff.mpr ⟨hqH, hqJ⟩⟩
        . exact mem_erase.mpr ⟨hrv, mem_sdiff.mpr ⟨hrH, hrJ⟩⟩)
    (by intros; omega)
  simp [Ne.symm hrq, hqZero, hrZero] at hPair
  change 4 ≤ markedShortage G H J v at hPair
  have hDef : T.card ≤ spokeDeficit G H J := by
    unfold spokeDeficit
    change T.card ≤ ∑ z ∈ T, (8 - spokes G H z)
    have he : (∑ _z ∈ T, (1 : Nat)) = T.card := by simp
    rw [← he]
    apply sum_le_sum
    intro z hz
    have hc := hSpokes z (mem_inter.mp hz).2
    omega
  have hFloor : 74 ≤ effective G J := effective_floor_at_local_eleven c.fourFree c.no14 hJ hLocal hJ11
  have hBudget := c.marked_budget hJ (mem_sdiff.mpr ⟨hvH, hvJ⟩)
  change effective G J + bareContacts G (J \ H) v + spokeDeficit G H J + markedShortage G H J v ≤
    5 * J.card + 2 * H.card + T.card at hBudget
  rw [hJ11, hH] at hBudget
  omega

#print axioms rank_twelve_no_eight_ten_a_every_terminal_selects_p
end Erdos151.Order67
