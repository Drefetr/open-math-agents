import Order67ThirteenHighSixSpokeCutoff
import Order67ThirteenHighElevenTenExtra

/-! Remove all exceptional (9,7) terms from the maximum-row and grade-ten bounds. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

theorem no_seven_grade_nine_filter (c : ManyHigh.Context G H)
    (cut : SixSpokesAboveEight G) (I : Finset (Fin 67)) :
    (I.filter fun x => bareDegree G x=9 ∧ spokes G H x=7)=∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨_,hb,hs⟩ := mem_filter.mp hx
  have sub : (lows H).filter (Bare G x) ⊆ univ.filter fun y => Bare G x y ∧ bareDegree G y≤5 :=
    fun y hy => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2,c.lowGrade y (mem_sdiff.mp (mem_filter.mp hy).1).2⟩
  have lim : spokes G H x≤6 := (card_le_card sub).trans (cut x (by omega))
  omega

theorem rank_eleven_six_spoke_maximum (c : ManyHigh.Context G H)
    (hH : H.card=13) (ha : G.indepNum=11) (cut : SixSpokesAboveEight G)
    {J : Finset (Fin 67)} (ind : G.IsIndepSet J) (size : J.card=11) {u} (hu : u∈H \ J) :
    10+bareContacts G J u+bareContacts G (J \ H) u≤3*(J∩H).card := by
  have z := rank_eleven_maximum_a_contact_bound c hH ha ind size hu
  rw [no_seven_grade_nine_filter c cut,card_empty,add_zero] at z
  exact z

theorem rank_eleven_six_spoke_ten (c : ManyHigh.Context G H)
    (hH : H.card=13) (ha : G.indepNum=11) (cut : SixSpokesAboveEight G)
    {u} (hu : u∈H) (ten : bareDegree G u=10) :
    spokes G H u≤5 ∧
    (spokes G H u=5 → OrdinaryLocal G (bareRow G u) ∧ ∃ y∈H, Bare G u y ∧ bareDegree G y=10) ∧
    (∀ y, G.Adj u y → ¬Bare G u y → 4*spokes G H u≤10+(if y∈H then 3 else 0)) := by
  have six := thirteen_high_eleven_grade_ten_spokes_le_six c hH ha hu ten
  refine ⟨?_,?_,?_⟩
  · by_contra! lt
    apply rank_eleven_zero_eights_no_ten_six_of_grade_cap c hH ha _
      (fun x hx => rank_eleven_high_bare_degree_le_ten_round4 c hH ha hx) hu ten (by omega)
    rw [rank_eleven_eight_spoke_highs_empty c hH ha,card_empty]
  · intro hs
    constructor
    · by_contra nloc
      obtain ⟨J,_,_,_,_,z⟩ := rank_eleven_nonlocal_ten_five_has_two_selected_a c hH ha hu ten hs nloc
      rw [no_seven_grade_nine_filter c cut,card_empty] at z
      omega
    · rcases rank_eleven_ten_five_has_ten_mate_or_two_a c hH ha hu ten hs with h|h
      · exact h
      rw [no_seven_grade_nine_filter c cut,card_empty] at h
      omega
  · intro y ay n
    have z := rank_eleven_ten_nonbare_neighbour_a_cost c hH ha hu ten ay n
    dsimp only at z
    rw [no_seven_grade_nine_filter c cut,card_empty,add_zero] at z
    exact z

#print axioms no_seven_grade_nine_filter
#print axioms rank_eleven_six_spoke_maximum
#print axioms rank_eleven_six_spoke_ten
end Erdos151.Order67
