import Order67ThirteenHighTwelveElevenTwoNearTenFinish
import Order67ThirteenHighTwelveElevenTwoLowPrivate

/-! Near-nine exclusions for an (11,2) hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (bare_row_independent low_contacts_drop_at_most_one)

open Classical in
/-- Every high ordinary neighbor of a pure (11,2) hub has grade at most nine. -/
theorem rank_twelve_eleven_two_ordinary_high_neighbor_grade_le_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hxH : x ∈ H) (hux : G.Adj u x) : bareDegree G x ≤ 9 := by
  have hBare := rank_twelve_eleven_two_pure c hH hAlpha hSpokes huH hu11 hu2 x hux
  exact rank_twelve_eleven_two_neighbor_grade_le_nine c hH hAlpha hSpokes huH hu11 hu2 hxH hBare
open Classical in
/-- A narrow independent nine retaining seven low contacts to the leaf is
impossible when it retains eight total contacts or has high grades at most nine. -/
theorem rank_twelve_eleven_two_leaf_no_nine_width_two_retaining_seven
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ z ∈ H, spokes G H z ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu2 : spokes G H u = 2)
    (hvH : v ∈ H) (huv : Bare G u v) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card ≤ 2)
    (hRet : 7 ≤ bareContacts G (I \ H) v)
    (hStrong : 8 ≤ bareContacts G I v ∨ ∀ x ∈ I ∩ H, bareDegree G x ≤ 9) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
    have hDrop := low_contacts_drop_at_most_one (H := H) v hStep
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_eleven_two_leaf_no_ten_width_four_retaining_six c hH hAlpha hSpokes
      huH hu11 hu2 hvH huv hv8 hv7 hJ hJ10 (by omega) (by omega)
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hContacts := bareContacts_partition (I := I) (H := H) (G := G) v
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hCards := card_sdiff_add_card_inter I H
  rcases hStrong with hTotal | hGrade
  · have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 11)
      (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
    omega
  · have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 9) hGrade
    omega


#print axioms rank_twelve_eleven_two_ordinary_high_neighbor_grade_le_nine
#print axioms rank_twelve_eleven_two_leaf_no_nine_width_two_retaining_seven
end Erdos151.Order67
