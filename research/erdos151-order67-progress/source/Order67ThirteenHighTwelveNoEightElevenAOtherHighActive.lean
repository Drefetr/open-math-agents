import Order67ThirteenHighTwelveNoEightElevenAPTerminalSelectedExternalV
import Order67ThirteenHighTwelveNoEightPAEdgeBipartition

/-! The sole non-A, non-P high is active when there are eleven A highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_eleven_a_other_high_meets_a
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA11 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 11)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hqp : q ≠ p)
    (hqNotA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∃ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), Bare G x q := by
  by_contra hn
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G q ∩ H
  have hInactive : ∀ x ∈ A, ¬ Bare G x q := by intro x hx hxq; exact hn ⟨x, hx, hxq⟩
  have hpNotA : p ∉ A := by intro h; have := (mem_filter.mp h).2.1; omega
  have hAsub : A ⊆ H := filter_subset _ _
  have hA11' : A.card = 11 := hA11
  have hOut2 : (H \ A).card = 2 := by rw [card_sdiff_of_subset hAsub, hH, hA11']
  have hPairSub : ({p,q} : Finset (Fin 67)) ⊆ H \ A := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with he | he
    . subst x; exact mem_sdiff.mpr ⟨hpH, hpNotA⟩
    . subst x; exact mem_sdiff.mpr ⟨hqH, hqNotA⟩
  have hPair2 : ({p,q} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hqp]
  have hOut : H \ A = {p,q} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
  have hBsub : B ⊆ {p} := by
    intro x hx
    have hqx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    have hxNotA : x ∉ A := by
      intro hxA
      have hxq : Bare G x q := ⟨hqx.1.symm, fun ⟨z, hxz, hqz⟩ => hqx.2 ⟨z, hqz, hxz⟩⟩
      exact (hInactive x hxA) hxq
    have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxNotA⟩
    rw [hOut] at hxOut
    simp only [mem_insert, mem_singleton] at hxOut
    rcases hxOut with he | he
    . exact mem_singleton.mpr he
    . exact False.elim (hqx.1.ne he.symm)
  obtain ⟨p', hp'H, hp'10, a, haH, ha9, ha7, hap'⟩ :=
    rank_twelve_no_eight_a_grade_ten_exists_p_a_edge c hH hAlpha hSpokes hpH hp10 hvH hv9 hv7
  have hpp' := rank_twelve_no_eight_eleven_a_unique_grade_ten c hH hAlpha hSpokes hA11 hpH hp10 hp'H hp'10 hvH hv9 hv7
  subst p'
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes haH ha9 ha7
  have hpJ : p ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hap'⟩, hpH⟩)
  by_cases hqJ : q ∈ J
  . have hqV := rank_twelve_no_eight_eleven_a_p_terminal_selected_external_v c hH hAlpha hSpokes hA11
      hpH hp10 hpJ hqH hqp hqJ hqNotA haH ha9 ha7 hJ hLocal hJ11 hWidth hRet hTotal
    have hB1 : B.card = 1 := by
      have hc := (bare_row_cut (G := G) (H := H) q).1
      change B.card + spokes G H q = bareDegree G q at hc
      omega
    have hpNot : p ∉ B := by
      intro hpB
      have hqpBare := (mem_filter.mp (mem_inter.mp hpB).1).2
      exact (hJ hqJ hpJ hqp) hqpBare.1
    have hEmpty : B = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hxP : x = p := mem_singleton.mp (hBsub hx)
      subst x
      exact hpNot hx
    rw [hEmpty] at hB1
    simp at hB1
  . have hqa : q ≠ a := by intro he; subst q; exact hqNotA (mem_filter.mpr ⟨haH, ha9, ha7⟩)
    have hShort := rank_twelve_no_eight_p_a_terminal_zero_shortage c hH hAlpha hSpokes
      hpH hp10 haH ha9 ha7 hap' hJ hLocal hJ11 hWidth hKeep hRet
    have hqHigh := hShort.2 q (mem_sdiff.mpr ⟨hqH, hqJ⟩) hqa
    have hContactSub : (J ∩ H).filter (Bare G q) ⊆ B := by
      intro x hx
      exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, (mem_inter.mp (mem_filter.mp hx).1).2⟩
    have hc := card_le_card (hContactSub.trans hBsub)
    simp only [card_singleton] at hc
    change bareContacts G (J ∩ H) q ≤ 1 at hc
    omega

#print axioms rank_twelve_no_eight_eleven_a_other_high_meets_a
end Erdos151.Order67
