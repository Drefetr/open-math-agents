import Order67ThirteenHighTwelveEightTenFamilyBudget
import Order67ThirteenHighTwelveSevenElevenImpossible

/-! Every eight-spoke ten must budget for its largest allowable high support and its exterior neighbors. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows)

open Classical in
noncomputable def highSupportWidth
    {V : Type*} [DecidableEq V] (adj : V → V → Prop) (P : Finset V) (p : V) : ℕ :=
  (P.powerset.filter (fun S => p ∉ S ∧ P.filter (adj p) ⊆ S ∧
    ∀ x ∈ S, ∀ y ∈ S, ¬ adj x y)).sup Finset.card

open Classical in
theorem rank_twelve_eight_ten_support_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12) :
    let P := eightTenHighs G H
    let d (p : Fin 67) := max (bareContacts G (H \ P) p) (6 - highSupportWidth (Bare G) P p)
    let F := P.biUnion (exclusiveLows G H)
    (∀ p ∈ P, 4 ≤ highSupportWidth (Bare G) P p ∧ d p ≤ 2 ∧ F.card + 2 * d p ≤ 45) ∧
      4 * P.card + (∑ p ∈ P, d p) ≤ F.card := by
  intro P d F
  have hPH : P ⊆ H := filter_subset _ _
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → spokes G H x ≠ 7 :=
    fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc
  have hEach (p : Fin 67) (hp : p ∈ P) :
      (4 ≤ highSupportWidth (Bare G) P p ∧ d p ≤ 2 ∧ F.card + 2 * d p ≤ 45) ∧
      4 + d p ≤ (exclusiveLows G H p).card := by
    obtain ⟨hpH,hp8,hp10⟩ := mem_filter.mp hp
    obtain ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hTot,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha hpH hp10 hp8
    obtain ⟨hFour,hCount,hDef⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hpH
      hJ hJ12 hJ6 hRet.ge hTot
    have hpJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (lt_of_lt_of_le (by decide : 0 < 6) hRet.ge)
    let S := J ∩ P
    have hEx : (H \ P).filter (Bare G p) ⊆ (J ∩ H) \ S := by
      intro x hx
      obtain ⟨h,hpx⟩ := mem_filter.mp hx
      obtain ⟨hxH,hxP⟩ := mem_sdiff.mp h
      have hxJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpx⟩,hxH⟩)
      exact mem_sdiff.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,fun h => hxP (mem_inter.mp h).2⟩
    have hSH : S ⊆ J ∩ H := fun x hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,hPH (mem_inter.mp hx).2⟩
    have hExCard := card_le_card hEx
    rw [card_sdiff_of_subset hSH,hJ6] at hExCard
    change bareContacts G (H \ P) p ≤ 6 - S.card at hExCard
    have hFour' : 4 ≤ S.card := hFour
    have hS6 : S.card ≤ 6 := (card_le_card hSH).trans hJ6.le
    have hSup : S.card ≤ highSupportWidth (Bare G) P p := by
      unfold highSupportWidth
      apply le_sup
      simp only [mem_filter,mem_powerset]
      refine ⟨inter_subset_right,fun h => hpJ (mem_inter.mp h).1,?_,?_⟩
      · intro x hx
        obtain ⟨hxP,hpx⟩ := mem_filter.mp hx
        have hxH := hPH hxP
        exact mem_inter.mpr ⟨hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpx⟩,hxH⟩),hxP⟩
      · intro x hx y hy hxy
        exact hJ (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy.1.ne hxy.1
    have hD : d p ≤ 6 - S.card := max_le hExCard (Nat.sub_le_sub_left hSup 6)
    have hD2 : d p ≤ 2 := by omega
    have hDDef : d p ≤ spokeDeficit G H J := by change 6 ≤ S.card + spokeDeficit G H J at hCount; omega
    have hF := rank_twelve_eight_ten_family_coverage ctx hJ hJ12 hJ6
    change F.card ≤ 33 + 2 * S.card at hF
    have hE := rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha hpH hJ hJ12 hJ6 hRet.ge
    exact ⟨⟨hFour'.trans hSup,hD2,by omega⟩,(Nat.add_le_add_left hDDef 4).trans hE⟩
  refine ⟨fun p hp => (hEach p hp).1,?_⟩
  have hDisj : (P : Set (Fin 67)).PairwiseDisjoint (exclusiveLows G H) := by
    intro x hx y hy hne
    exact Finset.disjoint_left.mpr fun l hlx hly =>
      hne.symm ((mem_filter.mp hlx).2.2 y (hPH hy) (mem_filter.mp hly).2.1)
  have hUp := sum_le_sum (s := P) (f := fun p => 4 + d p) (g := fun p => (exclusiveLows G H p).card)
    (fun p hp => (hEach p hp).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul,Nat.mul_comm P.card 4,← card_biUnion hDisj] at hUp
  exact hUp

#print axioms rank_twelve_eight_ten_support_budget
end Erdos151.Order67
