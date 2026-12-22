import Order67ThirteenHighTenEightNeighbourTwoContactLows
import Order67ThirteenHighTenRootedPivotWidth

/-! A nine-set at a two-contact neighbour retains its two highs and forces a second grade-ten high. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem two_contact_nine_start_terminal {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)} {y : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum=10) (hy : y∈H) (hb : 7≤bareDegree G y)
    (hi : G.IsIndepSet I) (h9 : I.card=9) (h2 : (I∩H).card=2)
    (hRow : bareRow G y ⊆ I) (hadj : ∀ z∈I, G.Adj y z) :
    ∃ e : Endpoint G H I, e.J.card=10 ∧ e.width=4 ∧ I∩H ⊆ e.J ∧
      bareDegree G y + 30 ≤ ∑ z ∈ e.J∩H, bareDegree G z := by
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H:=H) hi
  obtain ⟨hout,_,_,hf,_⟩ := LocalEndpoint.ordinary_probe_floor ctx (ha.le.trans (by decide))
    (by omega : 7≤I.card) hadj e
  have hEnd := e.independent.card_le_indepNum.trans_eq ha
  have hSize := e.size
  have hWidth := e.high_growth
  have hContact := e.retains_contacts _ hRow
  have heq : bareRow G y ∩ e.J = e.J.filter (Bare G y) := by ext z; simp [bareRow,and_comm]
  rw [TwelveHighUpper.bare_row_card,heq] at hContact
  change bareDegree G y ≤ e.totalContacts y + e.steps at hContact
  have hFloor := e.raw_root_floor ctx hy hout
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ z ∈ e.J∩H, bareDegree G z at hRaw
  have hSum := sum_le_sum (s:=e.J∩H) (g:=fun _ => 10)
    (fun z _ => (bare_degree_le_independence_number G z).trans_eq ha)
  rw [sum_const,smul_eq_mul] at hSum
  change (∑ z ∈ e.J∩H, bareDegree G z) ≤ e.width*10 at hSum
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card+e.width=e.J.card at hPart
  have h10 : e.J.card=10 ∧ e.floor=63 := by rcases hf with h | h | h | h <;> omega
  have h4 : e.width=4 := by omega
  have hzero : ((I∩H) \ e.J).card=0 := by omega
  have hret : I∩H ⊆ e.J := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hzero)
  exact ⟨e,h10.1,h4,hret,by omega⟩

theorem rank_ten_original_top_score_two_contact_probe {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      let P := H.filter (Bare G x)
      bareHighExcess G H (bareRow G x)=12 →
      (∑ y ∈ P,(ordinaryContacts G (lows H) y-purity G y))=61 →
      ∃ (y : Fin 67) (I : Finset (Fin 67)) (e : Endpoint G H I),
        y∈P ∧ bareContacts G H y=2 ∧ 7≤bareContacts G e.J y ∧ x∈e.J ∧
        e.J.card=10 ∧ e.width=4 ∧ 38≤∑ z ∈ e.J∩H,bareDegree G z := by
  intro H x hx hx8 P he hl
  have h13 : H.card=13 := hc
  have hLow (z : Fin 67) (hz : z∉H) : bareDegree G z≤5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun z _ => bare_low_spokes_le_eight hG hn hLow z⟩
  have hPc : P.card=8 := hx8
  obtain ⟨_,hCases,hCount,_⟩ := rank_ten_original_eight_neighbours_top_low_score hG hc hn ha x hx hx8 he hl
  have gradeBudget := ((rank_ten_original_eight_neighbours_grade_budget hG hc hn ha x hx hx8).2 he).1
  change (∑ y ∈ P, (bareDegree G y-5))=27 at gradeBudget
  have hpick : ∃ y∈P, bareContacts G H y=2 ∧ 8≤bareDegree G y := by
    by_contra! hmiss
    have hEach (y : Fin 67) (hy : y∈P) : bareDegree G y-5 ≤ 2+(if bareContacts G H y=4 then 2 else 0) := by
      rcases hCases y hy with h2 | h4
      · have hh := hmiss y hy h2
        have ne : bareContacts G H y ≠ 4 := by change bareContacts G H y=2 at h2; omega
        rw [if_neg ne]
        omega
      · have info := rank_ten_original_top_score_four_contact_grades hG hc hn ha x hx hx8 he hl y hy h4
        change bareContacts G H y=4 at h4
        rw [if_pos h4]
        rcases info.1 with ⟨hg,_⟩ | ⟨hg,_⟩ <;> omega
    have hh := sum_le_sum hEach
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hPc,hCount,gradeBudget] at hh
    omega
  obtain ⟨y,hy,h2,h8⟩ := hpick
  let W := nonbareOrdinary G y ∩ lows H
  have casesY := rank_ten_original_top_score_two_contact_low_sets hG hc hn ha x hx hx8 he hl y hy h2
  have hT : ∃ T ⊆ W, G.IsIndepSet T ∧ bareDegree G y+T.card=9 := by
    rcases casesY with h7 | hE | hN
    · omega
    · have hW : W.card=2 := hE.2.2.1
      obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0<W.card)
      exact ⟨{z},singleton_subset_iff.mpr hz,by simp,by simp [hE.1]⟩
    · exact ⟨∅,empty_subset _,by simp,by simp [hN.1]⟩
  obtain ⟨T,hTW,hIT,h9⟩ := hT
  have hSub : T ⊆ nonbareOrdinary G y := hTW.trans inter_subset_left
  obtain ⟨hInd,hDis⟩ := TwelveHighEleven.bare_row_union_nonbare_independent hIT hSub
  let I := bareRow G y ∪ T
  have hSize : I.card=9 := by rw [show I=bareRow G y ∪ T from rfl,card_union_of_disjoint hDis,TwelveHighUpper.bare_row_card]; exact h9
  have hIH : I∩H=bareRow G y∩H := by
    ext z
    simp only [I,mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1.elim id (fun ht => False.elim ((mem_sdiff.mp (mem_inter.mp (hTW ht)).2).2 h.2)),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  have hWidth : (I∩H).card=2 := by rwa [hIH,(ManyHigh.bare_row_cut (G:=G) (H:=H) y).2]
  have hA (z : Fin 67) (hz : z∈I) : G.Adj y z := by
    rcases mem_union.mp hz with h | h
    · exact (mem_filter.mp h).2.1
    · exact (G.mem_neighborFinset _ _).mp (mem_filter.mp (hSub h)).1
  obtain ⟨e,h10,h4,hret,hMass⟩ := two_contact_nine_start_terminal ctx ha (mem_filter.mp hy).1
    (by omega : 7≤bareDegree G y) hInd hSize hWidth subset_union_left hA
  have hxH : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hxJ : x∈e.J := hret (hIH ▸ mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,RankTwelveCrossing.flipBare (mem_filter.mp hy).2⟩,hxH⟩)
  have hcY := e.retains_contacts (bareRow G y) (show bareRow G y ⊆ I from subset_union_left)
  have eqY : bareRow G y ∩ e.J = e.J.filter (Bare G y) := by ext z; simp [bareRow,and_comm]
  rw [TwelveHighUpper.bare_row_card,eqY] at hcY
  change bareDegree G y ≤ bareContacts G e.J y + e.steps at hcY
  have hSteps : e.J.card=I.card+e.steps := e.size
  exact ⟨y,I,e,hy,h2,by omega,hxJ,h10,h4,by omega⟩

theorem rank_ten_original_eight_neighbours_top_score_second_ten {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G=13) (hn : ∀ T, Safe G T → T.card≤13)
    (ha : G.indepNum=10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6≤bareDegree G z
    ∀ x, bareDegree G x=10 → bareContacts G H x=8 →
      let P := H.filter (Bare G x)
      bareHighExcess G H (bareRow G x)=12 →
      (∑ y ∈ P,(ordinaryContacts G (lows H) y-purity G y))=61 →
      ∃ z ∈ H \ insert x P, bareDegree G z=10 := by
  intro H x hx hx8 P he hl
  obtain ⟨y,I,e,_,_,_,hxJ,_,h4,hMass⟩ := rank_ten_original_top_score_two_contact_probe hG hc hn ha x hx hx8 he hl
  change 38≤∑ z∈e.J∩H,bareDegree G z at hMass
  have hxH : x∈H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  by_contra! hnone
  have hEach (z : Fin 67) (hz : z∈e.J∩H) : bareDegree G z≤9+(if z=x then 1 else 0) := by
    by_cases eq : z=x
    · simp [eq,hx]
    · have hnotP : z∉P := fun hP => e.independent hxJ (mem_inter.mp hz).1 (mem_filter.mp hP).2.1.ne (mem_filter.mp hP).2.1
      have ho := hnone z (mem_sdiff.mpr ⟨(mem_inter.mp hz).2,by simpa [eq] using hnotP⟩)
      have hmax := (bare_degree_le_independence_number G z).trans_eq ha
      simp [eq]; omega
  have hh := sum_le_sum hEach
  have hxmem := mem_inter.mpr ⟨hxJ,hxH⟩
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq',if_pos hxmem] at hh
  change _ ≤ e.width*9+1 at hh
  omega

#print axioms rank_ten_original_top_score_two_contact_probe
#print axioms two_contact_nine_start_terminal
#print axioms rank_ten_original_eight_neighbours_top_score_second_ten
end Erdos151.Order67.RankTenJoint
