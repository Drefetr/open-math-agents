import Order67ThirteenHighTenEightNeighbourFourContactGrades

/-! Low nonbare neighbours of the five two-contact highs in the top row. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical


private theorem low_nonbare_partition {G : SimpleGraph (Fin 67)} (H : Finset (Fin 67)) (y : Fin 67) :
    bareContacts G H y + ordinaryContacts G (lows H) y =
      bareDegree G y + (nonbareOrdinary G y ∩ lows H).card := by
  have hLsplit := card_filter_add_card_filter_not (s := (lows H).filter (G.Adj y)) (Bare G y)
  have hLbare : ((lows H).filter (G.Adj y)).filter (Bare G y) = (lows H).filter (Bare G y) := by
    ext y
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,h.2.1⟩,h.2⟩⟩
  have hLnonbare : ((lows H).filter (G.Adj y)).filter (fun z => ¬ Bare G y z) =
      nonbareOrdinary G y ∩ lows H := by
    ext y
    simp only [nonbareOrdinary,mem_filter,mem_inter,mem_neighborFinset]
    tauto
  rw [hLbare,hLnonbare] at hLsplit
  change bareContacts G (lows H) y + (nonbareOrdinary G y ∩ lows H).card = ordinaryContacts G (lows H) y at hLsplit
  have hb := (ManyHigh.bare_row_cut (G := G) (H := H) y).1
  rw [(ManyHigh.bare_row_cut (G := G) (H := H) y).2] at hb
  change bareContacts G H y + bareContacts G (lows H) y = bareDegree G y at hb
  omega

theorem rank_ten_original_top_score_two_contact_low_sets {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      let P := H.filter (Bare G x)
      bareHighExcess G H (bareRow G x)=12 →
      (∑ y ∈ P,(ordinaryContacts G (lows H) y - purity G y))=61 →
      ∀ y ∈ P, bareContacts G H y=2 →
        let W := nonbareOrdinary G y ∩ lows H
        (bareDegree G y=7 ∧ ¬PureAt G y ∧ W.card=5 ∧
          ∀ I ⊆ W, G.IsIndepSet I → I.card≤2) ∨
        (bareDegree G y=8 ∧ ¬PureAt G y ∧ W.card=2 ∧
          ∀ I ⊆ W, G.IsIndepSet I → I.card≤1) ∨
        (bareDegree G y=9 ∧ PureAt G y ∧ W.card=0) := by
  intro H x hx10 hx8 P hE hL
  have hH : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hPc : P.card=8 := hx8
  have hxH : x ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  let d (z : Fin 67) := bareContacts G H z
  let b (z : Fin 67) := bareDegree G z-5
  let l (z : Fin 67) := ordinaryContacts G (lows H) z-purity G z
  let s (z : Fin 67) := 2*(2*b z+l z)
  have hd1 (y : Fin 67) (hy : y ∈ P) : 1≤d y := card_pos.mpr ⟨x,mem_filter.mpr
    ⟨hxH,RankTwelveCrossing.flipBare (mem_filter.mp hy).2⟩⟩
  have hd5 (y : Fin 67) (hy : y ∈ P) : d y ≤ 5 := by
    have hSub : H.filter (Bare G y) ⊆ H \ P := by
      intro z hz
      refine mem_sdiff.mpr ⟨(mem_filter.mp hz).1,fun ht => ?_⟩
      exact (mem_filter.mp hy).2.2 ⟨z,(mem_filter.mp ht).2.1.symm,(mem_filter.mp hz).2.1.symm⟩
    have hh := card_le_card hSub
    rw [card_sdiff_of_subset (filter_subset _ _),hH,hPc] at hh
    exact hh
  have hRow (y : Fin 67) (hy : y ∈ P) : s y ≤ 26+d y := eight_neighbour_row_score ctx hH ha
    (fun _ hz => (mem_filter.mp hz).2) (mem_filter.mp hy).1 (hd1 y hy)
  have hB := ((rank_ten_original_eight_neighbours_grade_budget hG hc hn ha x hx10 hx8).2 hE).1
  change (∑ y ∈ P,b y)=27 at hB
  change (∑ y ∈ P,l y)=61 at hL
  have hs : (∑ y ∈ P,s y)=230 := by
    dsimp only [s]
    rw [← mul_sum,sum_add_distrib,← mul_sum,hB,hL]
    decide
  have ht := (rank_ten_original_eight_neighbours_contact_bound hG hc hn ha x hx10 hx8).2.1
  change (∑ y ∈ P,d y) ≤ 22 at ht
  have rhs : (∑ y ∈ P,(26+d y)) = 208+∑ y ∈ P,d y := by
    rw [sum_add_distrib,sum_const,smul_eq_mul,hPc]
  have hTotal := sum_le_sum hRow
  rw [hs,rhs] at hTotal
  have hdTotal : (∑ y ∈ P,d y)=22 := by omega
  have hEq (y : Fin 67) (hy : y ∈ P) := (sum_eq_sum_iff_of_le hRow).mp (by rw [hs,rhs]; omega) y hy
  intro y hy h2 W
  have he := hEq y hy
  change 2*(2*(bareDegree G y-5)+(ordinaryContacts G (lows H) y-purity G y))=26+bareContacts G H y at he
  rw [h2] at he
  have hyH := (mem_filter.mp hy).1
  have hb6 : 6≤bareDegree G y := (mem_filter.mp hyH).2
  obtain ⟨_,_,hThin,hOrd,_⟩ := initial_high_caps ctx hH ha hyH
  have hb9 := hThin (by omega)
  have hPart := ordinary_degree_high_low_partition G H y
  change ordinaryContacts G (lows H) y + ordinaryContacts G H y = G.degree y at hPart
  have hHighLe : bareContacts G H y ≤ ordinaryContacts G H y := card_le_card (fun z hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩)
  have hLowPart := low_nonbare_partition (G:=G) H y
  change bareContacts G H y + ordinaryContacts G (lows H) y = bareDegree G y + W.card at hLowPart
  have hMax := degree_le_thirteen_of_no_safe_fourteen hG
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card≤13) (hn S hSafe)) y
  by_cases hp : PureAt G y
  · have hdeg := pure_vertex_degree_eq_bare_degree hp
    have h1 : purity G y=1 := by simp [purity,hp]
    have hLow := RankTenLowDegreeLuna.pure_low_contacts_eq_spokes (H:=H) hp
    have hGrade := ElevenHighThirteen.bare_grade_spoke_split (G:=G) (H:=H) y
    exact Or.inr (Or.inr ⟨by omega,hp,by omega⟩)
  · have h0 : purity G y=0 := by simp [purity,hp]
    have hnot : bareDegree G y ≠ 9 := fun h9 => hp
      (grade_nine_pure_of_at_most_three_high_bare_contacts ctx ha
        (fun z hz => (by decide : 5≤6).trans (mem_filter.mp hz).2) h9 (by omega))
    have hB (I : Finset (Fin 67)) (hI : I ⊆ W) (hi : G.IsIndepSet I) :=
      thin_nonbare_low_extra_budget ctx ha hb6 (by omega : bareContacts G H y ≤ 3) hi hI
    rcases (show bareDegree G y=7 ∨ bareDegree G y=8 by omega) with h7 | h8
    · exact Or.inl ⟨h7,hp,by omega,fun I hI hi => by have := hB I hI hi; omega⟩
    · exact Or.inr (Or.inl ⟨h8,hp,by omega,fun I hI hi => by have := hB I hI hi; omega⟩)

#print axioms rank_ten_original_top_score_two_contact_low_sets
end Erdos151.Order67.RankTenJoint
