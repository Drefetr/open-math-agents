import Order67ThirteenHighTwelveNoEightAGradeTenNeighborLowBudget
import Order67ThirteenHighTwelveNoEightPATerminalZeroShortage

/-! The third high adjacent to a P has an A neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_ten_a_nonadjacent_tens_third_meets_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p r q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hrH : r ∈ H) (hr10 : bareDegree G r = 10) (hpr : p ≠ r)
    (hqOut : q ∈ H \ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)))
    (hqp : q ≠ p) (hqr : q ≠ r) (hpq : Bare G p q)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∃ u ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), Bare G u q := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G p ∩ H
  have hprNe : p ≠ r := hpr
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hrNotA : r ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hpOut : p ∈ H \ A := mem_sdiff.mpr ⟨hpH, hpNotA⟩
  have hrOut : r ∈ H \ A := mem_sdiff.mpr ⟨hrH, hrNotA⟩
  have hOut3 : (H \ A).card = 3 := by
    have hAsub : A ⊆ H := filter_subset _ _
    rw [card_sdiff_of_subset hAsub, hH]
    change A.card = 10 at hA10
    omega
  have hTripleSub : ({p,r,q} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hTriple3 : ({p,r,q} : Finset (Fin 67)).card = 3 := by simp [hprNe, Ne.symm hqp, Ne.symm hqr]
  have hOut : H \ A = {p,r,q} := (eq_of_subset_of_card_le hTripleSub (by omega)).symm
  have hp5 := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7).2
  have hB5 : B.card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) p).1
    change B.card + spokes G H p = bareDegree G p at hc
    omega
  have hNon : (B ∩ A).Nonempty := by
    by_contra hn
    have hEmpty : B ∩ A = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hSub : B ⊆ H \ A := by
      intro x hxB
      have hxH := (mem_inter.mp hxB).2
      have hxA : x ∉ A := by
        intro hxA
        have hx : x ∈ B ∩ A := mem_inter.mpr ⟨hxB, hxA⟩
        rw [hEmpty] at hx
        simpa using hx
      exact mem_sdiff.mpr ⟨hxH, hxA⟩
    have hc := card_le_card hSub
    omega
  obtain ⟨a, ha⟩ := hNon
  have haB := (mem_inter.mp ha).1
  have haA := (mem_inter.mp ha).2
  have hpa := (mem_filter.mp (mem_inter.mp haB).1).2
  have hap : Bare G a p := ⟨hpa.1.symm, fun ⟨z, haz, hpz⟩ => hpa.2 ⟨z, hpz, haz⟩⟩
  have haH := (mem_filter.mp haA).1
  have haType := (mem_filter.mp haA).2
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH haType.1 haType.2
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hap⟩, hpH⟩)
  have hrJ : r ∉ J := by
    intro hrJ
    have hp5' := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hpH hp10 haH haType.1 haType.2).2
    have hr5' := (rank_twelve_no_eight_a_grade_ten_at_least_seven c hH hAlpha hSpokes hrH hr10 haH haType.1 haType.2).2
    have hDelta := rank_twelve_eleven_retaining_five_deficit_le_two c hH hAlpha hSpokes haH hJ hJ11 hRet
    have hPair := sum_le_sum_of_subset_of_nonneg (s := ({p,r} : Finset (Fin 67))) (t := J ∩ H)
      (f := fun z => 7 - spokes G H z)
      (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl
          . exact mem_inter.mpr ⟨hpJ, hpH⟩
          . exact mem_inter.mpr ⟨hrJ, hrH⟩)
      (by intros; omega)
    simp [hpr, hp5', hr5'] at hPair
    omega
  have hqJ : q ∉ J := fun hqJ => (hJ hpJ hqJ hpq.1.ne) hpq.1
  have hqa : q ≠ a := fun he => (mem_sdiff.mp hqOut).2 (he ▸ haA)
  have hSat := rank_twelve_no_eight_p_a_terminal_zero_shortage c hH hAlpha hSpokes
    hpH hp10 haH haType.1 haType.2 hap hJ hLocal hJ11 hWidth hKeep hRet
  have hqHigh := hSat.2 q (mem_sdiff.mpr ⟨(mem_sdiff.mp hqOut).1, hqJ⟩) hqa
  by_contra hn
  have hNoA : ∀ x ∈ A, ¬ Bare G x q := by
    intro x hx hxq
    exact hn ⟨x, hx, hxq⟩
  have hSub : (J ∩ H).filter (Bare G q) ⊆ {p} := by
    intro x hx
    have hxJ := (mem_inter.mp (mem_filter.mp hx).1).1
    have hxH := (mem_inter.mp (mem_filter.mp hx).1).2
    have hqx := (mem_filter.mp hx).2
    by_cases hxA : x ∈ A
    . have hxq : Bare G x q := ⟨hqx.1.symm, fun ⟨t, hxt, hqt⟩ => hqx.2 ⟨t, hqt, hxt⟩⟩
      exact False.elim ((hNoA x hxA) hxq)
    . have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxA⟩
      rw [hOut] at hxOut
      simp only [mem_insert, mem_singleton] at hxOut
      rcases hxOut with he | he | he
      . exact mem_singleton.mpr he
      . exact False.elim (hrJ (he ▸ hxJ))
      . exact False.elim (hqJ (he ▸ hxJ))
  have hc := card_le_card hSub
  simp only [card_singleton] at hc
  change bareContacts G (J ∩ H) q ≤ 1 at hc
  omega

#print axioms rank_twelve_no_eight_ten_a_nonadjacent_tens_third_meets_a
end Erdos151.Order67
