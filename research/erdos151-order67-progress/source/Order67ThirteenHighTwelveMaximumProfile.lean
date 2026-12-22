import Order67ThirteenHighTwelvePurity

/-! Maximum-twelve profiles in the no-eight-spoke rank-twelve branch. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
/-- Every maximum twelve-set has selected seven-spoke deficit at most two. -/
theorem rank_twelve_maximum_selected_deficit_le_two
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    (∑ v ∈ I ∩ H, (7 - spokes G H v)) ≤ 2 := by
  classical
  have hSome : (H \ I).Nonempty := by
    by_contra hn
    have hEmpty : H \ I = ∅ := not_nonempty_iff_eq_empty.mp hn
    have hHI := sdiff_eq_empty_iff_subset.mp hEmpty
    have h := card_le_card hHI
    omega
  obtain ⟨u, hu⟩ := hSome
  have hBudget := thirteen_high_twelve_marked_deficit_budget c hH hAlpha hSpokes hI hI12 hu
  omega

open Classical in
/-- Every selected high in a maximum twelve-set has at least five low spokes
and bare degree at most ten. -/
theorem rank_twelve_maximum_selected_high_profile
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    ∀ v ∈ I ∩ H, 5 ≤ spokes G H v ∧ bareDegree G v ≤ 10 := by
  intro v hv
  have hvH := (mem_inter.mp hv).2
  have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  have hTerm := single_le_sum (s := I ∩ H) (f := fun x => 7 - spokes G H x)
    (fun _ _ => Nat.zero_le _) hv
  have hs := hSpokes v hvH
  have hs5 : 5 ≤ spokes G H v := by omega
  have hb := rank_twelve_no_eight_bare_degree_le_eleven c hH hAlpha hSpokes hvH
  have hb10 : bareDegree G v ≤ 10 := by
    by_contra! hLarge
    have hb11 : bareDegree G v = 11 := by omega
    have h := rank_twelve_grade_eleven_spokes_le_four c hH hAlpha hSpokes hvH hb11
    omega
  exact ⟨hs5, hb10⟩

open Classical in
/-- Every maximum twelve-set has at least six highs. -/
theorem rank_twelve_maximum_high_width_ge_six
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ w ∈ H, spokes G H w ≤ 7) (hI : G.IsIndepSet I) (hI12 : I.card = 12) :
    6 ≤ (I ∩ H).card := by
  have hDelta := rank_twelve_maximum_selected_deficit_le_two c hH hAlpha hSpokes hI hI12
  have hUpper := rank_twelve_no_eight_raw_deficit_bound (I := I) c hH hAlpha hSpokes
  rw [hI12] at hUpper
  have hLocal := ordinary_local_of_maximum_independent hI (hI12.trans hAlpha.symm)
  have hFloor : 84 ≤ effective G I := effective_floor_at_local_twelve c.fourFree c.no14 hI hLocal hI12
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  omega

#print axioms rank_twelve_maximum_selected_deficit_le_two
#print axioms rank_twelve_maximum_selected_high_profile
#print axioms rank_twelve_maximum_high_width_ge_six
end Erdos151.Order67
