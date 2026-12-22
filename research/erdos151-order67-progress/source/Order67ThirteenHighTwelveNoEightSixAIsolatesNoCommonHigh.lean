import Order67ThirteenHighTwelveNoEightSixATwoEdgesCenter

/-! When A has an edge, two isolated A highs have no common high bare neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_six_a_isolates_no_common_high
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a b v w q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (ha : a ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hb : b ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hv : v ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hw : w ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7))
    (hab : G.Adj a b) (hvw : v ≠ w)
    (hvIso : ∀ z ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ G.Adj v z)
    (hwIso : ∀ z ∈ H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7), ¬ G.Adj w z)
    (hqH : q ∈ H) (hvq : Bare G v q) (hwq : Bare G w q) : False := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  have hvType := (mem_filter.mp hv).2
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes (mem_filter.mp hv).1 hvType.1 hvType.2
  let X := A ∩ J
  let O := A \ J
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes
    (mem_filter.mp hv).1 hJ hJ11 hWidth hRet hTotal
  have hEq : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) = X := by
    ext z
    simp [X, A, and_assoc, and_left_comm, and_comm]
  rw [hEq] at hFour
  have hParts := card_sdiff_add_card_inter A J
  change O.card + X.card = A.card at hParts
  change A.card = 6 at hA6
  have hO2 : O.card ≤ 2 := by omega
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hvO : v ∈ O := mem_sdiff.mpr ⟨hv, hvJ⟩
  have hwa : w ≠ a := by intro he; subst w; exact (hwIso b hb) hab
  have hwb : w ≠ b := by intro he; subst w; exact (hwIso a ha) hab.symm
  have hva : v ≠ a := by intro he; subst v; exact (hvIso b hb) hab
  have hvb : v ≠ b := by intro he; subst v; exact (hvIso a ha) hab.symm
  have hwJ : w ∈ J := by
    by_contra hwJ
    have hwO : w ∈ O := mem_sdiff.mpr ⟨hw, hwJ⟩
    have hPairSub : ({v,w} : Finset (Fin 67)) ⊆ O := by simp [hvO, hwO, insert_subset_iff]
    have hPair : ({v,w} : Finset (Fin 67)).card = 2 := by simp [hvw]
    have hOeq : O = {v,w} := (eq_of_subset_of_card_le hPairSub (by omega)).symm
    have haJ : a ∈ J := by
      by_contra haJ
      have haO : a ∈ O := mem_sdiff.mpr ⟨ha, haJ⟩
      rw [hOeq] at haO
      simp only [mem_insert, mem_singleton] at haO
      rcases haO with he | he
      . exact hva he.symm
      . exact hwa he.symm
    have hbJ : b ∈ J := by
      by_contra hbJ
      have hbO : b ∈ O := mem_sdiff.mpr ⟨hb, hbJ⟩
      rw [hOeq] at hbO
      simp only [mem_insert, mem_singleton] at hbO
      rcases hbO with he | he
      . exact hvb he.symm
      . exact hwb he.symm
    exact (hJ haJ hbJ hab.ne) hab
  have hqJ : q ∈ J := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvq⟩, hqH⟩)
  exact (hJ hwJ hqJ hwq.1.ne) hwq.1

#print axioms rank_twelve_no_eight_six_a_isolates_no_common_high
end Erdos151.Order67
