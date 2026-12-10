import Order67ThirteenHighTwelveNoEightNineSevenLocalTenRemaining

/-! A (9,6) fourth anchor forces every omitted high to two crossings. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (spokeDeficit markedShortage)

open Classical in
theorem rank_twelve_no_eight_nine_seven_local_ten_d_crossings
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {v d y : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hvH : v ∈ H) (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI10 : I.card = 10)
    (hWidth : (I ∩ H).card = 4) (hRet : 6 ≤ bareContacts G (I \ H) v)
    (hTotal : 8 ≤ bareContacts G I v)
    (hdI : d ∈ I) (hdH : d ∈ H) (hd9 : bareDegree G d = 9) (hd6 : spokes G H d = 6)
    (hyH : y ∈ H) (hyI : y ∉ I) (hyv : y ≠ v) :
    bareContacts G (I ∩ H) y = 2 := by
  let T := I ∩ H
  let P := T.filter (fun x => bareDegree G x = 10)
  have hvI := TwelveHighUpper.omitted_of_positive_low_contacts hI (by omega : 0 < bareContacts G (I \ H) v)
  have hBud := rank_twelve_no_eight_nine_seven_local_ten_three_tens c hH hAlpha hSpokes
    hvH hI hLocal hI10 hWidth hRet hTotal
  have hP3 : P.card = 3 := hBud.1
  have hdT : d ∈ T := mem_inter.mpr ⟨ hdI, hdH ⟩
  have hdP : d ∉ P := by simp [P, hd9]
  have hEachP : ∀ x ∈ P, 2 ≤ 7 - spokes G H x := by
    intro x hx
    have hxT := (mem_filter.mp hx).1
    have hx10 := (mem_filter.mp hx).2
    have hs := rank_twelve_no_eight_grade_ten_spokes_le_five c hH hAlpha hSpokes (mem_inter.mp hxT).2 hx10
    omega
  have hSumP := sum_le_sum hEachP
  rw [sum_const, smul_eq_mul, hP3] at hSumP
  have hPsub : P ⊆ T.erase d := by
    intro x hx
    exact mem_erase.mpr ⟨ fun he => hdP (he ▸ hx), (mem_filter.mp hx).1 ⟩
  have hDom := sum_le_sum_of_subset_of_nonneg (s := P) (t := T.erase d)
    (f := fun x => 7 - spokes G H x) hPsub (by intros; omega)
  have hSplit := sum_erase_add T (fun x => 7 - spokes G H x) hdT
  have hDelta : 7 ≤ ∑ x ∈ T, (7 - spokes G H x) := by omega
  have hFloor : 63 ≤ effective G I := effective_floor_at_local_ten c.fourFree c.no14 hI hLocal hI10
  have hBudget := c.marked_budget hI (mem_sdiff.mpr ⟨ hvH, hvI ⟩)
  change effective G I + bareContacts G (I \ H) v + spokeDeficit G H I +
    markedShortage G H I v ≤ 5 * I.card + 2 * H.card + T.card at hBudget
  have hDef : spokeDeficit G H I = T.card + ∑ x ∈ T, (7 - spokes G H x) := by
    unfold spokeDeficit
    change (∑ x ∈ T, (8 - spokes G H x)) = _
    calc
      _ = ∑ x ∈ T, (1 + (7 - spokes G H x)) := by
        apply sum_congr rfl
        intro x hx
        have hs := hSpokes x (mem_inter.mp hx).2
        omega
      _ = _ := by rw [sum_add_distrib]; simp
  rw [hI10, hH, hDef] at hBudget
  have hShort : markedShortage G H I v = 0 := by omega
  have hTerm := single_le_sum (s := (H \ I).erase v) (f := fun x => 2 - bareContacts G T x)
    (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ hyv, mem_sdiff.mpr ⟨ hyH, hyI ⟩ ⟩)
  change 2 - bareContacts G T y ≤ markedShortage G H I v at hTerm
  rw [hShort] at hTerm
  have hc := rank_twelve_no_eight_nine_seven_local_ten_crossing_budget c hH hAlpha hSpokes
    hvH hI hLocal hI10 hWidth hRet hTotal hyH hyI hyv
  change 1 ≤ bareContacts G T y ∧ bareContacts G T y ≤ 2 ∧ markedShortage G H I v ≤ 1 at hc
  change bareContacts G T y = 2
  omega

#print axioms rank_twelve_no_eight_nine_seven_local_ten_d_crossings
end Erdos151.Order67
