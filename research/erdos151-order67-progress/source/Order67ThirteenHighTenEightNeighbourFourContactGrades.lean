import Order67ThirteenHighTenEightNeighbourEvenRows

/-! Each four-contact neighbour spends its entire ordinary high degree on bare edges at the top low score. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open scoped Classical

theorem rank_ten_original_top_score_four_contact_grades {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      let P := H.filter (Bare G x)
      bareHighExcess G H (bareRow G x)=12 →
      (∑ y ∈ P,(ordinaryContacts G (lows H) y - purity G y))=61 →
      ∀ y ∈ P, bareContacts G H y=4 →
        (bareDegree G y=8 ∧ G.degree y=13 ∨ bareDegree G y=9 ∧ G.degree y=11) ∧
        ¬PureAt G y ∧ ordinaryContacts G H y=4 ∧ ∀ z ∈ H, G.Adj y z → Bare G y z := by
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
  intro y hy h4
  have he := hEq y hy
  change 2*(2*(bareDegree G y-5)+(ordinaryContacts G (lows H) y-purity G y))=26+bareContacts G H y at he
  rw [h4] at he
  have hyH := (mem_filter.mp hy).1
  have hb6 : 6≤bareDegree G y := (mem_filter.mp hyH).2
  obtain ⟨_,_,hThin,hOrd,hLowBound⟩ := initial_high_caps ctx hH ha hyH
  have hb9 := hThin (by omega)
  have hHighLe : bareContacts G H y ≤ ordinaryContacts G H y := by
    apply card_le_card
    exact fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  have hPart := ordinary_degree_high_low_partition G H y
  change ordinaryContacts G (lows H) y + ordinaryContacts G H y = G.degree y at hPart
  have hpure : ¬PureAt G y := by
    intro hp
    have hpd := pure_vertex_degree_eq_bare_degree hp
    have hp1 : purity G y=1 := by simp [purity,hp]
    omega
  have hp0 : purity G y=0 := by simp [purity,hpure]
  have hCap : G.degree y≤(if bareDegree G y=9 then 11 else 13) := by
    simpa only [hp0,Nat.sub_zero,if_neg (show bareDegree G y≠10 by omega)] using hOrd
  have hCases : (bareDegree G y=8 ∧ G.degree y=13 ∨ bareDegree G y=9 ∧ G.degree y=11) ∧
      ordinaryContacts G H y=4 := by split_ifs at hCap <;> omega
  have hSub : H.filter (Bare G y) ⊆ H.filter (G.Adj y) := fun z hz =>
    mem_filter.mpr ⟨(mem_filter.mp hz).1,(mem_filter.mp hz).2.1⟩
  have heq : H.filter (Bare G y) = H.filter (G.Adj y) := eq_of_subset_of_card_le hSub (hCases.2.trans h4.symm).le
  exact ⟨hCases.1,hpure,hCases.2,fun z hz hadj => (mem_filter.mp (heq.symm ▸ mem_filter.mpr ⟨hz,hadj⟩)).2⟩

#print axioms rank_ten_original_top_score_four_contact_grades
end Erdos151.Order67.RankTenJoint
