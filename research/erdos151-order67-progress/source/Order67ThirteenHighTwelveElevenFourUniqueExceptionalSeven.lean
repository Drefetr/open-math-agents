import Order67ThirteenHighTwelveElevenFourUniqueExceptionalPair

/-! A marked eleven omitting two exceptional highs needs seven high anchors. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_twelve_eleven_four_exceptional_pair_eleven_at_least_seven
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {u q s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSpokes : ∀ y ∈ H, spokes G H y ≤ 7)
    (hUnique : ∀ y ∈ H, y ≠ u → bareDegree G y ≤ 10)
    (hCap : ∀ x ∈ H, x ≠ u → x ≠ q → x ≠ s → bareDegree G x ≤ 9)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hI11 : I.card = 11)
    (huI : u ∉ I) (hqI : q ∉ I) (hTotal : 9 ≤ bareContacts G I q) :
    7 ≤ (I ∩ H).card := by
  let A := I ∩ H
  have hEach : ∀ x ∈ A, bareDegree G x ≤ 9 + (if x = s then 1 else 0) := by
    intro x hx
    have hxI := (mem_inter.mp hx).1
    have hxH := (mem_inter.mp hx).2
    have hxu : x ≠ u := fun he => huI (he ▸ hxI)
    have hxq : x ≠ q := fun he => hqI (he ▸ hxI)
    by_cases hxs : x = s
    · have hh := hUnique x hxH hxu
      simp [hxs] at hh ⊢
      omega
    · have hh := hCap x hxH hxu hxq hxs
      simpa [hxs] using hh
  have hHigh := sum_le_sum hEach
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hHigh
  have hIndicator : (∑ x ∈ A, if x = s then 1 else 0) ≤ 1 := by
    have he : (∑ x ∈ A, if x = s then 1 else 0) = (A.filter (fun x => x = s)).card := by
      rw [← sum_filter]
      simp
    rw [he]
    exact card_le_one.mpr (by intro x hx y hy; have hxE := (mem_filter.mp hx).2; have hyE := (mem_filter.mp hy).2; omega)
  have hLow := sum_le_sum (s := I \ H) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul] at hLow
  have hCards := card_sdiff_add_card_inter I H
  change (I \ H).card + A.card = I.card at hCards
  have hPart := sum_sdiff (f := fun x => bareDegree G x) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ I \ H, bareDegree G x) + (∑ x ∈ A, bareDegree G x) = _ at hPart
  have hEx := single_le_sum (s := univ \ I) (f := fun x => bareContacts G I x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨ mem_univ _, hqI ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ x ∈ I, bareDegree G x) = effective G I + _ at hRaw
  have hFloor : 74 ≤ effective G I := effective_floor_at_local_eleven c.fourFree c.no14 hI hLocal hI11
  change 7 ≤ A.card
  omega

#print axioms rank_twelve_eleven_four_exceptional_pair_eleven_at_least_seven
end Erdos151.Order67
