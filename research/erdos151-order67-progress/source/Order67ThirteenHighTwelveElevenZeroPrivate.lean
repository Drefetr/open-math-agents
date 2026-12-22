import Order67ThirteenHighTwelveElevenZeroCut

open Finset SimpleGraph
namespace Erdos151.Order67
open ElevenHighThirteen (spokes effective)

open Classical in
/-- If the eleven-zero hub is omitted, all but at most one high have grade at most eight. -/
theorem rank_twelve_eleven_zero_omitted_raw_cap
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0)
    (huI : u ∉ I) :
    (∑ x ∈ I, bareDegree G x) ≤ 5 * I.card + 3 * (I ∩ H).card + 3 := by
  obtain ⟨w, hwH, hwu, hwNot, hLeaf⟩ := rank_twelve_eleven_zero_unique_exceptional_high hH huH hu11 hu0
  by_cases hwI : w ∈ I
  · exact rank_twelve_eleven_zero_exception_selected_raw_cap c hH hAlpha hSpokes huH hu11 hu0 hwH hLeaf huI hwI
  · have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 8) (by
      intro x hx
      have hxI := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      have hxu : x ≠ u := fun e => huI (e ▸ hxI)
      have hxw : x ≠ w := fun e => hwI (e ▸ hxI)
      exact rank_twelve_eleven_zero_neighbor_grade_le_eight c hH hAlpha hSpokes huH hu11 hu0 hxH (hLeaf x hxH hxu hxw))
    have hCards := card_sdiff_add_card_inter I H
    omega

open Classical in
/-- A narrow independent nine retaining seven contacts is impossible when it omits
an eleven-zero hub, or has at most one high. -/
theorem rank_twelve_eleven_zero_no_nine_retaining_seven
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu0 : spokes G H u = 0)
    (hI : G.IsIndepSet I) (hI9 : I.card = 9) (hWidth : (I ∩ H).card ≤ 2)
    (hNarrow : u ∉ I ∨ (I ∩ H).card ≤ 1)
    (hvI : v ∉ I) (hRet : 7 ≤ bareContacts G I v) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNot
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNot
    have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
    have hDrop := TwelveHighUpper.low_contacts_drop_at_most_one (H := ∅) v hStep
    simp only [sdiff_empty] at hDrop
    have hJRet : 5 ≤ bareContacts G J v := by omega
    have hvJ := TwelveHighUpper.omitted_of_positive_low_contacts (H := ∅) hJ
      (by simpa only [sdiff_empty] using (show 0 < bareContacts G J v by omega))
    have hChain : EnlargementChain I J 1 := .step hStep.size hStep.lost (.refl J)
    have hJWidth := enlargement_chain_high_count (H := H) hChain
    exact rank_twelve_eleven_zero_no_ten_width_four_retaining_five c hH hAlpha hSpokes
      huH hu11 hu0 hJ hJ10 (by omega) hvJ hJRet
  have hFloor : 52 ≤ effective G I := effective_floor_at_local_nine c.fourFree c.no14 hI hLocal hI9
  have hEx : 5 ≤ ∑ x ∈ univ \ I, (bareContacts G I x - 2) := by
    have h := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, hvI⟩)
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  rcases hNarrow with huI | hOne
  · have hUpper := rank_twelve_eleven_zero_omitted_raw_cap c hH hAlpha hSpokes huH hu11 hu0 huI
    omega
  · have hUpper := independent_bare_sum_high_low_cap c.lowGrade (I := I) (r := 11)
      (fun x hx => rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes (mem_inter.mp hx).2)
    have hCards := card_sdiff_add_card_inter I H
    omega

#print axioms rank_twelve_eleven_zero_no_nine_retaining_seven
#print axioms rank_twelve_eleven_zero_omitted_raw_cap
end Erdos151.Order67
