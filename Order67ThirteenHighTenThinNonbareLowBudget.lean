import Order67ThirteenHighTenRootedFiveWeight

/-! Thin high neighbourhoods leave no room for a grade-ten independent row with only low additions. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

theorem thin_nonbare_low_extra_budget {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 10) (hb : 6 ≤ bareDegree G x)
    (hh : bareContacts G H x ≤ 3) {T : Finset (Fin 67)} (hT : G.IsIndepSet T)
    (hLow : T ⊆ nonbareOrdinary G x ∩ lows H) : bareDegree G x + T.card ≤ 9 := by
  have hNB := hLow.trans inter_subset_left
  have ht := independent_extras_grade_budget ha hT hNB
  by_contra! h10
  obtain ⟨hInd,hDis⟩ := TwelveHighEleven.bare_row_union_nonbare_independent hT hNB
  let J := bareRow G x ∪ T
  have hN : J.card = 10 := by
    change (bareRow G x ∪ T).card = 10
    rw [card_union_of_disjoint hDis,TwelveHighUpper.bare_row_card]
    omega
  have hLoc := ordinary_local_of_maximum_independent hInd (hN.trans ha.symm)
  have hf := effective_floor_at_local_ten ctx.fourFree ctx.no14 hInd hLoc hN
  change 63 ≤ ElevenHighThirteen.effective G J at hf
  have hJH : J ∩ H = bareRow G x ∩ H := by
    ext y
    simp only [J,mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1.elim id (fun hy => False.elim ((mem_sdiff.mp (mem_inter.mp (hLow hy)).2).2 h.2)),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  have hW : (J ∩ H).card ≤ 3 := by
    rw [hJH,(ManyHigh.bare_row_cut (G := G) (H := H) x).2]
    exact hh
  have hxout : x ∉ J := by
    intro hx
    rcases mem_union.mp hx with hBare|hExtra
    · exact (mem_filter.mp hBare).2.1.ne rfl
    · exact (G.mem_neighborFinset x x).mp (mem_filter.mp (hNB hExtra)).1 |>.ne rfl
  have hContacts : bareDegree G x ≤ bareContacts G J x := by
    rw [← TwelveHighUpper.bare_row_card]
    exact card_le_card (fun y hy => mem_filter.mpr ⟨mem_union_left _ hy,(mem_filter.mp hy).2⟩)
  have hEx := single_le_sum (s := univ \ J) (f := fun y => bareContacts G J y-2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _,hxout⟩)
  have hBal := bareDegree_sum_eq_effective_add_excess hInd
  change (∑ y ∈ J, bareDegree G y) = ElevenHighThirteen.effective G J + ∑ y ∈ univ \ J, (bareContacts G J y-2) at hBal
  have hRaw := ctx.raw_partition_bound J
  have hSum := sum_le_sum (s := J ∩ H) (g := fun _ => 10) (fun y _ =>
    (bare_degree_le_independence_number G y).trans_eq ha)
  rw [sum_const,smul_eq_mul] at hSum
  have hPart := card_sdiff_add_card_inter J H
  omega

theorem thin_high_low_score {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 10) (hb6 : 6 ≤ bareDegree G x)
    (hb9 : bareDegree G x ≤ 9) (hh : bareContacts G H x ≤ 3)
    (hp : bareDegree G x = 9 → PureAt G x) :
    2*(bareDegree G x-5) + ordinaryContacts G (lows H) x ≤ 16-bareContacts G H x + purity G x := by
  let b := bareDegree G x
  have hD := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) x
  have hA (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x) (hi : G.IsIndepSet T) : T.card ≤ 10-b := by
    have := independent_extras_grade_budget ha hi hT
    dsimp [b]
    omega
  have hL (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x ∩ lows H) (hi : G.IsIndepSet T) : T.card ≤ 9-b := by
    have := thin_nonbare_low_extra_budget ctx ha hb6 hh hi hT
    dsimp [b]
    omega
  have hScore := (degree_refinement ctx.fourFree hD (by dsimp [b]; omega : 10-b ≤ 4)
    (by dsimp [b]; omega : 9-b ≤ 4) hA hL).2
  change ordinaryContacts G (lows H) x-purity G x ≤
    min (min 13 (b+nonbareRamseyCap (10-b)) - (if 10-b=0 then 1 else 0))
      (b+nonbareRamseyCap (9-b)) - bareContacts G H x at hScore
  by_cases hb : bareDegree G x = 9
  · have hP := hp hb
    rw [RankTenLowDegreeLuna.pure_low_contacts_eq_spokes hP,show purity G x = 1 by simp [purity,hP]]
    have := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
    omega
  · have hc : b = 6 ∨ b = 7 ∨ b = 8 := by dsimp [b]; omega
    change 2*(b-5) + _ ≤ _
    rcases hc with h|h|h <;> rw [h] at hScore ⊢ <;> norm_num [nonbareRamseyCap] at hScore ⊢ <;> omega

theorem rank_ten_original_ten_neighbours_omitted_contacts_le_nine {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x : Fin 67, bareContacts G H x = 10 →
      let P := H.filter (Bare G x)
      (∑ y ∈ P, bareContacts G H y) ≤ 19 ∧
      (∑ y ∈ P, bareContacts G (H \ insert x P) y) ≤ 9 := by
  intro H x hx
  let P := H.filter (Bare G x)
  let Q := H \ insert x P
  have hH : H.card = 13 := hc
  have hLow (y : Fin 67) (hy : y ∉ H) : bareDegree G y ≤ 5 := by
    by_contra! hb
    exact hy (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have hHigh (y : Fin 67) (hy : y ∈ H) : 6 ≤ bareDegree G y := (mem_filter.mp hy).2
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,hRows⟩ := top_high_contact_root_row_profile ctx hH ha hHigh hx
  obtain ⟨hW,hE,hQ⟩ := ten_high_neighbourhood_weighted_sums ctx hH ha hHigh hx 2 16 (by decide)
    (fun y hy => thin_high_low_score ctx ha (hRows y hy).1 (hRows y hy).2.2.2.2.1
      (hRows y hy).2.1 (hRows y hy).2.2.2.2.2)
  change 2*(13+bareHighExcess G H P) + (∑ y ∈ P, bareContacts G H y) + 88 ≤ 10*16 at hW
  change (∑ y ∈ P, bareContacts G H y) ≤ bareHighExcess G H P + 6 at hE
  change (∑ y ∈ P, bareContacts G Q y) + 10 ≤ ∑ y ∈ P, bareContacts G H y at hQ
  change (∑ y ∈ P, bareContacts G H y) ≤ 19 ∧ (∑ y ∈ P, bareContacts G Q y) ≤ 9
  constructor <;> omega

#print axioms thin_nonbare_low_extra_budget
#print axioms thin_high_low_score
#print axioms rank_ten_original_ten_neighbours_omitted_contacts_le_nine
end Erdos151.Order67.RankTenJoint
