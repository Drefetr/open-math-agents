import Order67ThirteenHighTwelveElevenFourUniqueExceptionalSeven

/-! Seven high anchors force excess at the two omitted old hubs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow)

open Classical in
theorem rank_twelve_eleven_four_exceptional_pair_no_seven_highs
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (huH : u ∈ H) (hqW : q ∈ (H \ bareRow G u).erase u)
    (hsS : s ∈ bareRow G u ∩ H)
    (hsAll : ((H \ bareRow G u).erase u).erase q ⊆ bareRow G s)
    (hCap : ∀ x ∈ H, x ≠ u → x ≠ q → x ≠ s → bareDegree G x ≤ 9)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI11 : I.card = 11)
    (huI : u ∉ I) (hqI : q ∉ I) (hsI : s ∉ I)
    (hWidth : (I ∩ H).card = 7) (hTotal : 9 ≤ bareContacts G I q) : False := by
  let B := bareRow G u
  let S := B ∩ H
  let W := (H \ B).erase u
  let T := I ∩ H
  let A := T ∩ B
  let D := T \ B
  have huq : q ≠ u := ne_of_mem_erase hqW
  have hqB := (mem_sdiff.mp (mem_of_mem_erase hqW)).2
  have hsq : s ≠ q := fun he => hqB (he ▸ (mem_inter.mp hsS).1)
  have hsu : s ≠ u := (mem_filter.mp (mem_inter.mp hsS).1).2.1.ne.symm
  have hCardsAD := card_sdiff_add_card_inter T B
  change D.card + A.card = T.card at hCardsAD
  have huContacts : A.card ≤ bareContacts G I u := by
    have hSub : A ⊆ I.filter (Bare G u) := by
      intro x hx
      exact mem_filter.mpr ⟨ (mem_inter.mp (mem_inter.mp hx).1).1, (mem_filter.mp (mem_inter.mp hx).2).2 ⟩
    exact card_le_card hSub
  have hsContacts : D.card ≤ bareContacts G I s := by
    have hSub : D ⊆ I.filter (Bare G s) := by
      intro x hx
      have hxT := (mem_sdiff.mp hx).1
      have hxI := (mem_inter.mp hxT).1
      have hxH := (mem_inter.mp hxT).2
      have hxu : x ≠ u := fun he => huI (he ▸ hxI)
      have hxq : x ≠ q := fun he => hqI (he ▸ hxI)
      have hxW : x ∈ W.erase q := mem_erase.mpr ⟨ hxq, mem_erase.mpr ⟨ hxu, mem_sdiff.mpr ⟨ hxH, (mem_sdiff.mp hx).2 ⟩ ⟩ ⟩
      exact mem_filter.mpr ⟨ hxI, (mem_filter.mp (hsAll hxW)).2 ⟩
    exact card_le_card hSub
  have hEach : ∀ x ∈ T, bareDegree G x ≤ 9 := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    exact hCap x (mem_inter.mp hx).2 (fun he => huI (he ▸ hxI))
      (fun he => hqI (he ▸ hxI)) (fun he => hsI (he ▸ hxI))
  have hHigh := sum_le_sum hEach
  rw [sum_const, smul_eq_mul] at hHigh
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + T.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) = _ at hPart
  have hEx := sum_le_sum_of_subset_of_nonneg (s := ({q,u,s} : Finset (Fin 67))) (t := univ \ I)
    (f := fun x => bareContacts G I x - 2)
    (by intro x hx; simp only [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl | rfl <;> exact mem_sdiff.mpr ⟨ mem_univ _, by assumption ⟩) (by intros; omega)
  simp [huq, hsq.symm, hsu.symm] at hEx
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change T.card = 7 at hWidth
  omega

#print axioms rank_twelve_eleven_four_exceptional_pair_no_seven_highs
end Erdos151.Order67
