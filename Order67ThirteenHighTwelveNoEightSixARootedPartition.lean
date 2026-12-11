import Order67ThirteenHighTwelveNoEightSixAFourTerminalOmittedIndependent

/-! At six A highs, each named A has an independent omitted side of size at most two. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_six_a_rooted_independent_partition
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∃ X : Finset (Fin 67), X ⊆ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) ∧
      G.IsIndepSet X ∧ G.IsIndepSet ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) \ X) ∧
      v ∈ (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) \ X ∧
      ((H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) \ X).card ≤ 2 := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  change A.card = 6 at hA6
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  let X := A ∩ J
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes
    hvH hJ hJ11 hWidth hRet hTotal
  have hEq : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) = X := by
    ext z
    simp [X, A, and_assoc, and_left_comm, and_comm]
  rw [hEq] at hFour
  have hPart := card_sdiff_add_card_inter A J
  change (A \ J).card + X.card = A.card at hPart
  have hO2 : (A \ J).card ≤ 2 := by omega
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hvO : v ∈ A \ J := mem_sdiff.mpr ⟨mem_filter.mpr ⟨hvH, hv9, hv7⟩, hvJ⟩
  have hOind : G.IsIndepSet (A \ J) := by
    by_cases hX4 : X.card = 4
    . have hFour' : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4 := by rw [hEq, hX4]
      exact rank_twelve_no_eight_six_a_four_terminal_omitted_independent c hH hAlpha hSpokes
        hvH hv9 hv7 hJ hLocal hJ11 hWidth hKeep hRet hTotal hFour'
    . have hO1 : (A \ J).card ≤ 1 := by omega
      intro x hx y hy hxy hAdj
      have hx' : x ∈ A \ J := by simpa using hx
      have hy' : y ∈ A \ J := by simpa using hy
      exact hxy ((card_le_one.mp hO1) x hx' y hy')
  have hDiff : A \ X = A \ J := by ext x; simp [X]
  refine ⟨X, inter_subset_left, hJ.mono (coe_subset.mpr inter_subset_right), ?_, ?_, ?_⟩
  . simpa [X, A] using hOind
  . rw [hDiff]; exact hvO
  . rw [hDiff]; exact hO2

#print axioms rank_twelve_no_eight_six_a_rooted_independent_partition
end Erdos151.Order67
