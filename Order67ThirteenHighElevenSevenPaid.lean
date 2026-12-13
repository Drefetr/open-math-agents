import Order67ThirteenHighElevenSevenCompanion
import Order67ThirteenHighElevenSixRetainedProfile
import Order67ThirteenHighElevenNineSixPureCutLuna

/-! The high vertices retained by the forced exchange have combined grade deficit at most two. -/
namespace Erdos151.Order67.ElevenSlack
open Finset SimpleGraph G13
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical
variable {G : Graph} {H : Finset (Fin 67)} {x y : Fin 67}

theorem seven_companion_paid (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (hx : x∈H) (g : bareDegree G x=8) (s : spokes G H x=7)
    (ny : y∉bareRow G x) (miss : ∀ z∈bareRow G x, ¬G.Adj y z) :
    8≤bareDegree G y ∧ 14≤bareDegree G y+spokes G H y ∧
    ∃ T : Finset (Fin 67), G.IsIndepSet T ∧ T.card=10 ∧ (T∩H).card=4 ∧
      y∈T ∧ (∑ z∈T∩H, (10-bareDegree G z))≤2 := by
  let A := bareRow G x
  let J := insert y A
  have size : J.card=9 := by
    have a : A.card=8 := (TwelveHighUpper.bare_row_card x).trans g
    rw [show J=insert y A from rfl,card_insert_of_notMem ny,a]
  have ind : G.IsIndepSet J := indep_insert_of_misses (TwelveHighUpper.bare_row_independent x) miss
  have low : 7≤bareContacts G (J \ H) x := by
    rw [←s]
    apply card_le_card
    intro z hz
    obtain ⟨l,b⟩ := mem_filter.mp hz
    have za : z∈A := mem_filter.mpr ⟨mem_univ _,b⟩
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem za,(mem_sdiff.mp l).2⟩,b⟩
  obtain ⟨_,T,ti,st,loc,ts,four,six,cap⟩ := seven_enlarge c hH ha cut ind size hx low
  have yh := seven_companion_high c hH ha cut hx g s ny miss
  have ac : A.card=8 := (TwelveHighUpper.bare_row_card x).trans g
  have loss := (card_le_card (sdiff_subset_sdiff_left T (show A⊆J from subset_insert _ _))).trans st.lost
  have sizeA := card_sdiff_add_card_inter A T
  have keep : (A∩T).card≤bareContacts G T x := by
    apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨(mem_inter.mp hz).2,(mem_filter.mp (mem_inter.mp hz).1).2⟩
  have yt : y∈T := by
    by_contra no
    have sub : A⊆T := by
      intro z hz
      by_contra nt
      have sm : ({y,z} : Finset (Fin 67))⊆J \ T := by
        intro w hw
        rcases mem_insert.mp hw with rfl | eq
        · exact mem_sdiff.mpr ⟨mem_insert_self _ _,no⟩
        · rw [mem_singleton.mp eq]
          exact mem_sdiff.mpr ⟨mem_insert_of_mem hz,nt⟩
      have ne : y≠z := by rintro rfl; exact ny hz
      have := (card_le_card sm).trans st.lost
      simp [ne] at this
    have b : spokes G H x≤bareContacts G (T \ H) x := by
      apply card_le_card
      intro z hz
      obtain ⟨l,h⟩ := mem_filter.mp hz
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨sub (mem_filter.mpr ⟨mem_univ _,h⟩),(mem_sdiff.mp l).2⟩,h⟩
    omega
  obtain ⟨rows,_,tot⟩ := six_retained_profile c hH ha ti loc ts four hx six (by omega) cap
  obtain ⟨a,b⟩ := rows y (mem_inter.mpr ⟨yt,yh⟩)
  exact ⟨a,b,T,ti,ts,four,yt,tot⟩

theorem seven_marked_types (c : ManyHigh.Context G H) (hH : H.card=13) (ha : G.indepNum=11)
    (cut : SixSpokesAboveEight G) (hx : x∈H) (g : bareDegree G x=8) (s : spokes G H x=7)
    (xy : G.Adj x y) (nb : ¬Bare G x y) :
    (bareDegree G y=8 ∧ 6 ≤ spokes G H y) ∨ (bareDegree G y=9 ∧ spokes G H y=5) := by
  have yh := seven_marked_high c hH ha cut hx g s xy nb
  obtain ⟨a,b,_⟩ := seven_companion_paid c hH ha cut hx g s (y:=y)
    (fun h => nb (mem_filter.mp h).2) (fun z hz yz => (mem_filter.mp hz).2.2 ⟨y,xy.symm,yz⟩)
  have top := rank_eleven_high_bare_degree_le_ten_round4 c hH ha yh
  have bd := grade_budget c hH ha cut yh
  have n : ¬Bare G y x := fun h => nb (bare_symm h)
  have ng : bareDegree G y≠10 := by
    intro ten
    have r := (rank_eleven_six_spoke_ten c hH ha cut yh ten).2.2 x xy.symm n
    rw [if_pos hx] at r
    omega
  have np (nine : bareDegree G y=9) (six : spokes G H y=6) : False :=
    n (rank_eleven_grade_nine_six_spoke_pure_of_cut c hH ha cut yh nine six x xy.symm)
  by_cases nine : bareDegree G y=9
  · have no : spokes G H y≠6 := np nine
    exact Or.inr ⟨nine,by omega⟩
  · exact Or.inl ⟨by omega,by omega⟩

#print axioms seven_companion_paid
#print axioms seven_marked_types
end Erdos151.Order67.ElevenSlack
