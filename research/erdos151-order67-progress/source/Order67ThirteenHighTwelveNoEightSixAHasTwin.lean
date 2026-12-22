import Order67ThirteenHighTwelveNoEightSixAIndependent

/-! Every A high has another A with the same two high spokes. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_six_a_has_twin
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 6)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7) :
    ∃ u ∈ H, u ≠ v ∧ bareDegree G u = 9 ∧ spokes G H u = 7 ∧
      bareRow G u ∩ H = bareRow G v ∩ H := by
  let A := H.filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)
  let B := bareRow G v ∩ H
  have hAind := rank_twelve_no_eight_six_a_independent c hH hAlpha hSpokes hA6
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  let T := J ∩ H
  let X := J ∩ A
  let O := A \ J
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes
    hvH hJ hJ11 hWidth hRet hTotal
  have hFilterEq : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) = X := by
    ext z
    simp [X, A, and_assoc]
  rw [hFilterEq] at hFour
  have hB2 : B.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) v).1
    change B.card + spokes G H v = bareDegree G v at hc
    omega
  have hBsub : B ⊆ T := by
    intro z hz
    exact mem_inter.mpr ⟨hKeep hz, (mem_inter.mp hz).2⟩
  have hvA : v ∈ A := mem_filter.mpr ⟨hvH, hv9, hv7⟩
  have hBX : Disjoint B X := by
    apply Finset.disjoint_left.mpr
    intro z hzB hzX
    have hvz := (mem_filter.mp (mem_inter.mp hzB).1).2
    have hzA := (mem_inter.mp hzX).2
    exact (hAind (by simpa [A] using hvA) (by simpa [A] using hzA) hvz.1.ne) hvz.1
  have hXT : X ⊆ T := by
    intro z hz
    exact mem_inter.mpr ⟨(mem_inter.mp hz).1, (mem_filter.mp (mem_inter.mp hz).2).1⟩
  have hUnionSub : B ∪ X ⊆ T := union_subset hBsub hXT
  have hc := card_le_card hUnionSub
  rw [card_union_of_disjoint hBX, hB2] at hc
  change T.card = 6 at hWidth
  have hX4 : X.card = 4 := by omega
  have hUnionCard : (B ∪ X).card = 6 := by rw [card_union_of_disjoint hBX, hB2, hX4]
  have hTunion : T = B ∪ X := (eq_of_subset_of_card_le hUnionSub (by omega)).symm
  have hParts := card_sdiff_add_card_inter A J
  have hInterEq : A ∩ J = X := by ext z; simp [X, and_comm]
  rw [hInterEq] at hParts
  change O.card + X.card = A.card at hParts
  change A.card = 6 at hA6
  have hO2 : O.card = 2 := by omega
  have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) v)
  have hvO : v ∈ O := mem_sdiff.mpr ⟨hvA, hvJ⟩
  have hNon : (O.erase v).Nonempty := card_pos.mp (by rw [card_erase_of_mem hvO, hO2]; omega)
  obtain ⟨u, huO⟩ := hNon
  have huv : u ≠ v := (mem_erase.mp huO).1
  have huO' := (mem_erase.mp huO).2
  have huA := (mem_sdiff.mp huO').1
  have huH := (mem_filter.mp huA).1
  have huType := (mem_filter.mp huA).2
  have huJ := (mem_sdiff.mp huO').2
  have hFour' : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4 := by rw [hFilterEq, hX4]
  have hSat := rank_twelve_no_eight_nine_seven_terminal_four_a_saturated c hH hAlpha hSpokes
    hvH hJ hLocal hJ11 hWidth hRet hTotal hFour'
  have huContact : bareContacts G T u = 2 := hSat.2.2.2.2 u (mem_sdiff.mpr ⟨huH, huJ⟩) huv
  let C := bareRow G u ∩ H
  have hC2 : C.card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) u).1
    change C.card + spokes G H u = bareDegree G u at hc
    omega
  have hContactSub : T.filter (Bare G u) ⊆ B := by
    intro z hz
    have hzT := (mem_filter.mp hz).1
    have huz := (mem_filter.mp hz).2
    rw [hTunion] at hzT
    rcases mem_union.mp hzT with hzB | hzX
    . exact hzB
    . have hzA := (mem_inter.mp hzX).2
      exact False.elim ((hAind (by simpa [A] using huA) (by simpa [A] using hzA) huz.1.ne) huz.1)
  have hContactEq : T.filter (Bare G u) = B := eq_of_subset_of_card_le hContactSub (by
    change B.card ≤ bareContacts G T u
    omega)
  have hContactC : T.filter (Bare G u) ⊆ C := by
    intro z hz
    exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hz).2⟩, (mem_inter.mp (mem_filter.mp hz).1).2⟩
  have hBC : B ⊆ C := hContactEq ▸ hContactC
  have hEq : C = B := (eq_of_subset_of_card_le hBC (by omega)).symm
  exact ⟨u, huH, huv, huType.1, huType.2, hEq⟩

#print axioms rank_twelve_no_eight_six_a_has_twin
end Erdos151.Order67
