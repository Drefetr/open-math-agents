import Order67ThirteenHighTenThinNonbareLowBudget
import Order67ThirteenHighOrdinaryProbeFloors

/-! A nine-set with a single high cannot enlarge to a ten when it retains five bare neighbours. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

theorem one_high_nonbare_low_extra_budget {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 10) (hx : x ∈ H) (hb : 6 ≤ bareDegree G x)
    (hh : bareContacts G H x ≤ 1) {T : Finset (Fin 67)} (hT : G.IsIndepSet T)
    (hLow : T ⊆ nonbareOrdinary G x ∩ lows H) : bareDegree G x + T.card ≤ 8 := by
  have hNB := hLow.trans inter_subset_left
  have ht := thin_nonbare_low_extra_budget ctx ha hb (hh.trans (by decide)) hT hLow
  by_contra! hn
  obtain ⟨hInd,hDis⟩ := TwelveHighEleven.bare_row_union_nonbare_independent hT hNB
  let I := bareRow G x ∪ T
  have hN : I.card = 9 := by
    change (bareRow G x ∪ T).card = 9
    rw [card_union_of_disjoint hDis,TwelveHighUpper.bare_row_card]
    omega
  have hIH : I ∩ H = bareRow G x ∩ H := by
    ext y
    simp only [I,mem_inter,mem_union]
    exact ⟨fun h => ⟨h.1.elim id (fun hy => False.elim ((mem_sdiff.mp (mem_inter.mp (hLow hy)).2).2 h.2)),h.2⟩,
      fun h => ⟨Or.inl h.1,h.2⟩⟩
  have hAdj (y : Fin 67) (hy : y ∈ I) : G.Adj x y := by
    rcases mem_union.mp hy with hBare | hExt
    · exact (mem_filter.mp hBare).2.1
    · exact (G.mem_neighborFinset x y).mp (mem_filter.mp (hNB hExt)).1
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (show G.IsIndepSet I from hInd)
  obtain ⟨hout,_,_,hf,_⟩ := LocalEndpoint.ordinary_probe_floor ctx (ha.le.trans (by decide))
    (by omega : 7 ≤ I.card) hAdj e
  have hEnd := e.independent.card_le_indepNum.trans_eq ha
  have hSize := e.size
  have hWidth := e.high_growth
  rw [hIH,(ManyHigh.bare_row_cut (G := G) (H := H) x).2] at hWidth
  have hContact := e.retains_contacts (bareRow G x) (show bareRow G x ⊆ I from subset_union_left)
  have heq : bareRow G x ∩ e.J = e.J.filter (Bare G x) := by ext y; simp [bareRow,and_comm]
  rw [TwelveHighUpper.bare_row_card,heq] at hContact
  change bareDegree G x ≤ e.totalContacts x + e.steps at hContact
  have hFloor := e.raw_root_floor ctx hx hout
  have hRaw := ctx.raw_partition_bound e.J
  change e.raw ≤ 5*(e.J \ H).card + ∑ y ∈ e.J ∩ H, bareDegree G y at hRaw
  have hSum := sum_le_sum (s := e.J ∩ H) (g := fun _ => 10) (fun y _ =>
    (bare_degree_le_independence_number G y).trans_eq ha)
  rw [sum_const,smul_eq_mul] at hSum
  change (∑ y ∈ e.J ∩ H, bareDegree G y) ≤ e.width*10 at hSum
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  rcases hf with hf|hf|hf|hf <;> omega

theorem one_high_low_score {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 10) (hx : x ∈ H)
    (hb6 : 6 ≤ bareDegree G x) (hb8 : bareDegree G x ≤ 8) (hh : bareContacts G H x = 1) :
    2*(bareDegree G x-5)+ordinaryContacts G (lows H) x ≤ 13+purity G x ∧
      (bareDegree G x ≤ 7 → 2*(bareDegree G x-5)+ordinaryContacts G (lows H) x ≤ 12+purity G x) := by
  let b := bareDegree G x
  have hD := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) x
  have hA (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x) (hi : G.IsIndepSet T) : T.card ≤ 10-b := by
    have := independent_extras_grade_budget ha hi hT
    dsimp [b]
    omega
  have hL (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x ∩ lows H) (hi : G.IsIndepSet T) : T.card ≤ 8-b := by
    have := one_high_nonbare_low_extra_budget ctx ha hx hb6 hh.le hi hT
    dsimp [b]
    omega
  have hScore := (degree_refinement ctx.fourFree hD (by dsimp [b]; omega : 10-b ≤ 4)
    (by dsimp [b]; omega : 8-b ≤ 4) hA hL).2
  change ordinaryContacts G (lows H) x-purity G x ≤ min
    (min 13 (b+nonbareRamseyCap (10-b)) - (if 10-b=0 then 1 else 0)) (b+nonbareRamseyCap (8-b)) - bareContacts G H x at hScore
  rw [hh] at hScore
  have hc : b = 6 ∨ b = 7 ∨ b = 8 := by dsimp [b]; omega
  change 2*(b-5) + _ ≤ _ ∧ (b ≤ 7 → 2*(b-5) + _ ≤ _)
  rcases hc with h|h|h <;> rw [h] at hScore ⊢ <;> norm_num [nonbareRamseyCap] at hScore ⊢ <;> omega

theorem rank_ten_original_ten_neighbours_omitted_contacts_le_eight {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    ∀ x : Fin 67, bareContacts G H x = 10 →
      let P := H.filter (Bare G x)
      (∑ y ∈ P, bareContacts G (H \ insert x P) y) +
        2*(P.filter (fun y => bareContacts G H y = 3)).card ≤ 8 := by
  intro H x hx
  let P := H.filter (Bare G x)
  let Q := H \ insert x P
  let N := ∑ y ∈ P, bareContacts G H y
  let W := P.filter (fun y => bareContacts G H y = 3)
  have hH : H.card = 13 := hc
  have hLow (y : Fin 67) (hy : y ∉ H) : bareDegree G y ≤ 5 := by
    by_contra! hb
    exact hy (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have hHigh (y : Fin 67) (hy : y ∈ H) : 6 ≤ bareDegree G y := (mem_filter.mp hy).2
  obtain ⟨_,hxH,hPc,_,_,_,_,_,_,_,_,hRows⟩ := top_high_contact_root_row_profile ctx hH ha hHigh hx
  change P.card = 10 at hPc
  have hThin (y : Fin 67) (hy : y ∈ P) := thin_high_low_score ctx ha
    (hRows y hy).1 (hRows y hy).2.2.2.2.1 (hRows y hy).2.1 (hRows y hy).2.2.2.2.2
  obtain ⟨_,hE,hQ⟩ := ten_high_neighbourhood_weighted_sums ctx hH ha hHigh hx 2 16 (by decide) hThin
  change N ≤ bareHighExcess G H P + 6 at hE
  change (∑ y ∈ P, bareContacts G Q y) + 10 ≤ N at hQ
  let score (y : Fin 67) := 12+bareContacts G H y-(if bareContacts G H y = 3 then 2 else 0)
  have hs (y : Fin 67) (hy : y ∈ P) :
      2*(bareDegree G y-5)+ordinaryContacts G (lows H) y ≤ score y + purity G y := by
    have hyx := (mem_filter.mp hy).2
    have hpos : 1 ≤ bareContacts G H y := card_pos.mpr ⟨x,mem_filter.mpr
      ⟨hxH,⟨hyx.1.symm,fun ⟨w,hw₁,hw₂⟩ => hyx.2 ⟨w,hw₂,hw₁⟩⟩⟩⟩
    have hMax := (hRows y hy).2.1
    by_cases h1 : bareContacts G H y = 1
    · have hGd := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
      have hSm := (hRows y hy).2.2.2.1
      have hB := (one_high_low_score ctx ha (mem_filter.mp hy).1 (hRows y hy).1 (by omega) h1).1
      simpa [score,h1] using hB
    · have hB := hThin y hy
      dsimp [score]
      split <;> omega
  have hWeighted := (top_high_contact_rooted_joint_score ctx hH ha hHigh hx 2
    (fun y => 2*(bareDegree G y-5)+G.degree y) score (fun _ _ => Nat.le_add_right _ _) hs).2
  change 2*(13+bareHighExcess G H P)+258 ≤ (∑ y ∈ P, score y)+170 at hWeighted
  have hCost (y : Fin 67) (_ : y ∈ P) :
      score y + (if bareContacts G H y = 3 then 2 else 0) = 12+bareContacts G H y := by
    dsimp [score]
    split <;> omega
  have hSum := sum_congr rfl hCost
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul,hPc] at hSum
  change (∑ y ∈ P, score y) + W.card*2 = 10*12 + N at hSum
  change (∑ y ∈ P, bareContacts G Q y) + 2*W.card ≤ 8
  omega

#print axioms one_high_nonbare_low_extra_budget
#print axioms one_high_low_score
#print axioms rank_ten_original_ten_neighbours_omitted_contacts_le_eight
end Erdos151.Order67.RankTenJoint
