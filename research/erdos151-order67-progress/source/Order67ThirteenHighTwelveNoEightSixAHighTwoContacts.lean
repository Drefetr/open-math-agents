import Order67ThirteenHighTwelveNoEightSixAHighNeighborsD

/-! Every high meeting A meets exactly one twin pair of A vertices. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_no_eight_six_a_high_contact_exactly_two
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v z : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ t ∈ H, spokes G H t ≤ 7)
    (hA6 : (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)).card = 6)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hv7 : spokes G H v = 7)
    (hzH : z ∈ H) (hvz : Bare G v z) :
    bareContacts G (H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)) z = 2 := by
  let A := H.filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)
  have hvA : v ∈ A := mem_filter.mpr ⟨hvH, hv9, hv7⟩
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨t, hyt, hxt⟩ => h.2 ⟨t, hxt, hyt⟩⟩
  obtain ⟨u, huH, huv, hu9, hu7, hTwin⟩ := rank_twelve_no_eight_six_a_has_twin c hH hAlpha hSpokes hA6 hvH hv9 hv7
  have huA : u ∈ A := mem_filter.mpr ⟨huH, hu9, hu7⟩
  have hzRowV : z ∈ bareRow G v ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hvz⟩, hzH⟩
  have hzRowU : z ∈ bareRow G u ∩ H := hTwin.symm ▸ hzRowV
  have huz := (mem_filter.mp (mem_inter.mp hzRowU).1).2
  have hPairSub : ({v,u} : Finset (Fin 67)) ⊆ A.filter (Bare G z) := by
    intro t ht
    simp only [mem_insert, mem_singleton] at ht
    rcases ht with ht | ht
    . subst t; exact mem_filter.mpr ⟨hvA, hSym v z hvz⟩
    . subst t; exact mem_filter.mpr ⟨huA, hSym u z huz⟩
  have hPair2 : ({v,u} : Finset (Fin 67)).card = 2 := by simp [Ne.symm huv]
  have hLower := card_le_card hPairSub
  obtain ⟨J, hJ, hLocal, hJ11, hWidth, hKeep, hRet, hTotal⟩ :=
    rank_twelve_no_eight_nine_seven_six_high_terminal c hH hAlpha hSpokes hvH hv9 hv7
  have hzJ : z ∈ J := hKeep hzRowV
  let X := A ∩ J
  have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a c hH hAlpha hSpokes hvH hJ hJ11 hWidth hRet hTotal
  have hEq : ((J ∩ H).filter (fun t => bareDegree G t = 9 ∧ spokes G H t = 7)) = X := by
    ext t; simp [X, A, and_assoc, and_comm, and_left_comm]
  rw [hEq] at hFour
  have hParts := card_sdiff_add_card_inter A J
  change (A \ J).card + X.card = A.card at hParts
  change A.card = 6 at hA6
  have hO2 : (A \ J).card ≤ 2 := by omega
  have hContactSub : A.filter (Bare G z) ⊆ A \ J := by
    intro t ht
    have htA := (mem_filter.mp ht).1
    have hzt := (mem_filter.mp ht).2
    exact mem_sdiff.mpr ⟨htA, fun htJ => (hJ hzJ htJ hzt.1.ne) hzt.1⟩
  have hUpper := card_le_card hContactSub
  change bareContacts G A z = 2
  rw [hPair2] at hLower
  change 2 ≤ bareContacts G A z at hLower
  change bareContacts G A z ≤ _ at hUpper
  omega

#print axioms rank_twelve_no_eight_six_a_high_contact_exactly_two
end Erdos151.Order67
