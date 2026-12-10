import Order67ThirteenHighTwelveElevenThreeFourCommonTenGeometry

/-! Mixed degree-eleven hubs have no common grade-ten neighbor. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_three_four_no_common_ten
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u v x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hu11 : bareDegree G u = 11) (hu3 : spokes G H u = 3)
    (hvH : v ∈ H) (hvu : v ≠ u) (hv11 : bareDegree G v = 11) (hv4 : spokes G H v = 4)
    (hx : x ∈ (bareRow G u ∩ H) ∩ (bareRow G v ∩ H)) (hx10 : bareDegree G x = 10) : False := by
  let U := bareRow G u ∩ H
  let V := bareRow G v ∩ H
  have hxU := (mem_inter.mp hx).1
  have hux := (mem_filter.mp (mem_inter.mp hxU).1).2
  have hGeo := rank_twelve_eleven_three_four_common_ten_geometry c hH hAlpha hSpokes
    huH hu11 hu3 hvH hvu hv11 hv4 hx hx10
  obtain ⟨ a, ha, ha9, ha7 ⟩ := rank_twelve_eleven_three_four_common_a c hH hAlpha hSpokes
    huH hu11 hu3 hvH hvu hv11 hv4
  have haU := (mem_inter.mp ha).1
  have haV := (mem_inter.mp ha).2
  have haH := (mem_inter.mp haU).2
  have hua := (mem_filter.mp (mem_inter.mp haU).1).2
  have hva := (mem_filter.mp (mem_inter.mp haV).1).2
  obtain ⟨ I, hI, hLocal, hI10, hWidth, huI, hKeep, hRet, hTotal ⟩ :=
    rank_twelve_eleven_three_nine_seven_forces_retained_local_ten c hH hAlpha hSpokes
      huH hu11 hu3 haH hua ha9 ha7
  have hav : Bare G a v := ⟨ hva.1.symm, fun ⟨ z, haz, hvz ⟩ => hva.2 ⟨ z, hvz, haz ⟩ ⟩
  have hvI : v ∈ I := hKeep (mem_inter.mpr ⟨ mem_filter.mpr ⟨ mem_univ _, hav ⟩, hvH ⟩)
  let T := I ∩ H
  let A := (T.erase u).erase v
  have huT : u ∈ T := mem_inter.mpr ⟨ huI, huH ⟩
  have hvT : v ∈ T.erase u := mem_erase.mpr ⟨ hvu, mem_inter.mpr ⟨ hvI, hvH ⟩ ⟩
  have hA2 : A.card = 2 := by
    change ((T.erase u).erase v).card = 2
    rw [card_erase_of_mem hvT, card_erase_of_mem huT]
    change T.card = 4 at hWidth
    omega
  have hBudget := rank_twelve_eleven_three_local_ten_other_highs_budget c hH hAlpha hSpokes
    huH hu11 hu3 haH hI hLocal hI10 hWidth huI hRet hTotal
  have hDeltaCap := hBudget.2
  change (∑ z ∈ T.erase u, (7 - spokes G H z)) ≤ 3 at hDeltaCap
  have hDeltaSplit := sum_erase_add (T.erase u) (fun z => 7 - spokes G H z) hvT
  change (∑ z ∈ A, (7 - spokes G H z)) + (7 - spokes G H v) = _ at hDeltaSplit
  have hDelta0 : (∑ z ∈ A, (7 - spokes G H z)) = 0 := by omega
  have hEach : ∀ z ∈ A, bareDegree G z ≤ 9 := by
    intro z hz
    have hzT := mem_of_mem_erase (mem_of_mem_erase hz)
    have hzH := (mem_inter.mp hzT).2
    have hd := single_le_sum (s := A) (f := fun z => 7 - spokes G H z)
      (fun _ _ => Nat.zero_le _) hz
    have hs := hSpokes z hzH
    have hc := rank_twelve_no_eight_grade_deficit_bound c hH hAlpha hSpokes hzH
    omega
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, hA2] at hHigh
  have hHighU := sum_erase_add T (fun z => bareDegree G z) huT
  have hHighV := sum_erase_add (T.erase u) (fun z => bareDegree G z) hvT
  change (∑ z ∈ A, bareDegree G z) + bareDegree G v = _ at hHighV
  have hTsub : T ⊆ H \ (U ∪ V) := by
    intro z hz
    have hzI := (mem_inter.mp hz).1
    have hzH := (mem_inter.mp hz).2
    have hzU : z ∉ U := by
      intro hzU
      have huz := (mem_filter.mp (mem_inter.mp hzU).1).2.1
      exact hI huI hzI huz.ne huz
    have hzV : z ∉ V := by
      intro hzV
      have hvz := (mem_filter.mp (mem_inter.mp hzV).1).2.1
      exact hI hvI hzI hvz.ne hvz
    exact mem_sdiff.mpr ⟨ hzH, by simp [hzU, hzV] ⟩
  have hXcontact : 4 ≤ bareContacts G I x := by
    have hSub : T ⊆ I.filter (Bare G x) := by
      intro z hz
      have hzN : z ∈ H.filter (Bare G x) := hGeo.2.symm ▸ hTsub hz
      exact mem_filter.mpr ⟨ (mem_inter.mp hz).1, (mem_filter.mp hzN).2 ⟩
    have hh := card_le_card hSub
    change T.card ≤ bareContacts G I x at hh
    change T.card = 4 at hWidth
    omega
  have hxI : x ∉ I := by
    intro hxI
    exact hI huI hxI hux.1.ne hux.1
  have haI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) a)
  have hax : a ≠ x := by intro he; subst a; omega
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({a,x} : Finset (Fin 67))) (t := univ \ I)
    (f := fun z => bareContacts G I z - 2)
    (by intro z hz; simp only [mem_insert, mem_singleton] at hz; rcases hz with rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [hax] at hEx
  have hLow := sum_le_sum (s := I \ H) (fun z hz => c.lowGrade z (mem_sdiff.mp hz).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun z => bareDegree G z) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ z ∈ I \ H, bareDegree G z) + (∑ z ∈ T, bareDegree G z) = _ at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ z ∈ I, bareDegree G z) = effective G I + _ at hRaw
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  change T.card = 4 at hWidth
  omega

#print axioms rank_twelve_eleven_three_four_no_common_ten
end Erdos151.Order67
