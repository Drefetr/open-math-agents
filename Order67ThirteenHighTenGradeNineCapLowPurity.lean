import Order67ThirteenHighTenThinNonbareLowBudget
import Order67ThirteenHighOrdinaryProbeFloors

/-! A maximum grade of nine strengthens the nonbare-low budget at every grade-seven or grade-eight high with at most two high contacts. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

theorem grade_nine_cap_two_high_nonbare_low_extra_budget {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 10) (hx : x ∈ H) (hb : 7 ≤ bareDegree G x)
    (hCap : ∀ j ∈ H, bareDegree G j ≤ 9)
    (hh : bareContacts G H x ≤ 2) {T : Finset (Fin 67)} (hT : G.IsIndepSet T)
    (hLow : T ⊆ nonbareOrdinary G x ∩ lows H) : bareDegree G x + T.card ≤ 8 := by
  have hNB := hLow.trans inter_subset_left
  have ht := thin_nonbare_low_extra_budget ctx ha ((by decide : 6 ≤ 7).trans hb) (hh.trans (by decide)) hT hLow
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
  have hSum := sum_le_sum (s := e.J ∩ H) (g := fun _ => 9) (fun y hy =>
    hCap y (mem_inter.mp hy).2)
  rw [sum_const,smul_eq_mul] at hSum
  change (∑ y ∈ e.J ∩ H, bareDegree G y) ≤ e.width*9 at hSum
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  rcases hf with hf|hf|hf|hf <;> omega

theorem rank_ten_original_grade_nine_cap_low_purity {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 10) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (∀ j ∈ H, bareDegree G j ≤ 9) → ∀ x, bareDegree G x = 8 → bareContacts G H x ≤ 2 →
      ∀ l ∉ H, G.Adj x l → Bare G x l := by
  intro H hCap x hx8 hh l hl hxl
  have hxH : x ∈ H := mem_filter.mpr ⟨mem_univ _,by omega⟩
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hb
    exact hz (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have hH : H.card = 13 := hc
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  by_contra hnB
  have hlN : l ∈ nonbareOrdinary G x ∩ lows H := mem_inter.mpr
    ⟨mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hxl,hnB⟩,mem_sdiff.mpr ⟨mem_univ _,hl⟩⟩
  have h := grade_nine_cap_two_high_nonbare_low_extra_budget ctx ha hxH (by omega) hCap hh
    (T := {l}) (by simp) (singleton_subset_iff.mpr hlN)
  simp [hx8] at h

#print axioms grade_nine_cap_two_high_nonbare_low_extra_budget
#print axioms rank_ten_original_grade_nine_cap_low_purity
end Erdos151.Order67.RankTenJoint
