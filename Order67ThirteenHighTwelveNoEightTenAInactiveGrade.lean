import Order67ThirteenHighTwelveNoEightTenAExternalInactive

/-! An inactive non-P external high has grade at most eight. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_ten_a_inactive_non_p_grade_le_eight
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q r v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA10 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 10)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hqp : q ≠ p)
    (hqNotA : q ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hrH : r ∈ H) (hrp : r ≠ p) (hrq : r ≠ q)
    (hrNotA : r ∉ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hqInactive : ∀ x ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ Bare G x q) :
    bareDegree G q ≤ 8 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G q ∩ H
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
  have hBsub : B ⊆ ({p,r} : Finset (Fin 67)) := by
    intro x hx
    have hqx := (mem_filter.mp (mem_inter.mp hx).1).2
    have hxH := (mem_inter.mp hx).2
    have hxNotA : x ∉ A := by
      intro hxA
      have hxq : Bare G x q := ⟨hqx.1.symm, fun ⟨z, hxz, hqz⟩ => hqx.2 ⟨z, hqz, hxz⟩⟩
      exact (hqInactive x hxA) hxq
    have hxOut : x ∈ H \ A := mem_sdiff.mpr ⟨hxH, hxNotA⟩
    rw [hOut] at hxOut
    simp only [mem_insert, mem_singleton] at hxOut ⊢
    rcases hxOut with he | he | he
    . exact Or.inl he
    . exact False.elim (hqx.1.ne he.symm)
    . exact Or.inr he
  have hc := card_le_card hBsub
  have hPair2 : ({p,r} : Finset (Fin 67)).card = 2 := by simp [Ne.symm hrp]
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  change B.card + spokes G H q = bareDegree G q at hCut
  have hqSpokes := hSpokes q hqH
  have hqGrade := rank_twelve_no_eight_high_grade_le_ten c hH hAlpha hSpokes hqH
  have hqNot10 : bareDegree G q ≠ 10 := by
    intro he
    have heq := rank_twelve_no_eight_ten_a_unique_grade_ten c hH hAlpha hSpokes hA10 hpH hp10 hqH he hvH hv9 hv7
    exact hqp heq.symm
  have hqNot9 : bareDegree G q ≠ 9 := by
    intro he
    have hs : spokes G H q = 7 := by omega
    exact hqNotA (mem_filter.mpr ⟨hqH, he, hs⟩)
  omega

#print axioms rank_twelve_no_eight_ten_a_inactive_non_p_grade_le_eight
end Erdos151.Order67
