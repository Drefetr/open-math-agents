import Order67ThirteenHighTenThinNonbareLowBudget
import Order67ThirteenHighOrdinaryProbeFloors

/-! With nine high neighbours, an ordinary edge among the four remaining highs limits retained-pivot width to three. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (lows spokes)
open AtMostFiveHigh (ordinaryContacts)
open TwelveHighEleven (nonbareOrdinary)
open scoped Classical

theorem nine_pivot_nonedgeless_nonbare_low_extra_budget {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x v : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 10) (hx : x ∈ H) (hb : 6 ≤ bareDegree G x)
    (hH : H.card = 13) (hv : v ∈ H) (hpv : Bare G x v) (hNine : bareContacts G H v = 9)
    (hRest : ¬ G.IsIndepSet ((H \ H.filter (Bare G v) : Finset (Fin 67)) : Set (Fin 67)))
    (hh : bareContacts G H x ≤ 2) {T : Finset (Fin 67)} (hT : G.IsIndepSet T)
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
  have hwTen (hne : e.J.card = 10) : e.width ≤ 3 := by
    by_cases hvJ : v ∈ e.J
    · let P := H.filter (Bare G v)
      have hPc : P.card = 9 := hNine
      have hSub : e.J ∩ H ⊆ H \ P := by
        intro j hj
        exact mem_sdiff.mpr ⟨(mem_inter.mp hj).2,fun hin =>
          e.independent hvJ (mem_inter.mp hj).1 (mem_filter.mp hin).2.1.ne (mem_filter.mp hin).2.1⟩
      have hLt : (e.J ∩ H).card < (H \ P).card := by
        apply card_lt_card (ssubset_of_subset_of_ne hSub ?_)
        intro hEq
        apply hRest
        change G.IsIndepSet ((H \ P : Finset (Fin 67)) : Set (Fin 67))
        rw [← hEq]
        exact e.independent.mono (by intro j hj; exact (mem_inter.mp hj).1)
      rw [card_sdiff_of_subset (show P ⊆ H from filter_subset _ _),hH,hPc] at hLt
      exact Nat.le_of_lt_succ hLt
    · have hGone : 0 < ((bareRow G x ∩ H) \ e.J).card := card_pos.mpr
        ⟨v,mem_sdiff.mpr ⟨mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hpv⟩,hv⟩,hvJ⟩⟩
      omega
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
  rcases hf with hf|hf|hf|hf
  · omega
  · have := hwTen hf.1
    omega
  · omega
  · omega

theorem nine_pivot_nonedgeless_low_score {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x v : Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum = 10) (hx : x ∈ H)
    (hb6 : 6 ≤ bareDegree G x) (hH : H.card = 13) (hv : v ∈ H)
    (hpv : Bare G x v) (hNine : bareContacts G H v = 9)
    (hRest : ¬ G.IsIndepSet ((H \ H.filter (Bare G v) : Finset (Fin 67)) : Set (Fin 67))) (hh : bareContacts G H x ≤ 2) :
    2*(bareDegree G x-5)+ordinaryContacts G (lows H) x ≤ 14-bareContacts G H x+purity G x ∧
      (bareDegree G x ≤ 7 → 2*(bareDegree G x-5)+ordinaryContacts G (lows H) x ≤ 13-bareContacts G H x+purity G x) ∧
      bareDegree G x ≤ 8 ∧ (bareDegree G x = 8 → ∀ l ∉ H, G.Adj x l → Bare G x l) := by
  have hBound {T : Finset (Fin 67)} (hT : G.IsIndepSet T) (hs : T ⊆ nonbareOrdinary G x ∩ lows H) :=
    nine_pivot_nonedgeless_nonbare_low_extra_budget ctx ha hx hb6 hH hv hpv hNine hRest hh hT hs
  have hb8 : bareDegree G x ≤ 8 := by simpa using hBound (T := ∅) (by simp) (empty_subset _)
  have hPure (he : bareDegree G x = 8) (l : Fin 67) (hl : l ∉ H) (hxl : G.Adj x l) : Bare G x l := by
    by_contra hab
    have hlN : l ∈ nonbareOrdinary G x ∩ lows H := mem_inter.mpr
      ⟨mem_filter.mpr ⟨(G.mem_neighborFinset x l).mpr hxl,hab⟩,mem_sdiff.mpr ⟨mem_univ _,hl⟩⟩
    have hh' := hBound (T := {l}) (by simp) (singleton_subset_iff.mpr hlN)
    simp [he] at hh'
  suffices hBoth : (2*(bareDegree G x-5)+ordinaryContacts G (lows H) x ≤ 14-bareContacts G H x+purity G x) ∧
      (bareDegree G x ≤ 7 → 2*(bareDegree G x-5)+ordinaryContacts G (lows H) x ≤ 13-bareContacts G H x+purity G x) by
    exact ⟨hBoth.1,hBoth.2,hb8,hPure⟩
  let b := bareDegree G x
  have hD := degree_le_thirteen_of_no_safe_fourteen ctx.fourFree
    (fun ⟨S,hS,hSafe⟩ => (by omega : ¬ S.card ≤ 13) (ctx.no14 S hSafe)) x
  have hA (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x) (hi : G.IsIndepSet T) : T.card ≤ 10-b := by
    have := independent_extras_grade_budget ha hi hT
    dsimp [b]
    omega
  have hL (T : Finset (Fin 67)) (hT : T ⊆ nonbareOrdinary G x ∩ lows H) (hi : G.IsIndepSet T) : T.card ≤ 8-b := by
    have := hBound hi hT
    dsimp [b]
    omega
  have hScore := (degree_refinement ctx.fourFree hD (by dsimp [b]; omega : 10-b ≤ 4)
    (by dsimp [b]; omega : 8-b ≤ 4) hA hL).2
  change ordinaryContacts G (lows H) x-purity G x ≤ min
    (min 13 (b+nonbareRamseyCap (10-b)) - (if 10-b=0 then 1 else 0)) (b+nonbareRamseyCap (8-b)) - bareContacts G H x at hScore
  have hc : b = 6 ∨ b = 7 ∨ b = 8 := by dsimp [b]; omega
  change 2*(b-5)+_ ≤ _ ∧ (b ≤ 7 → 2*(b-5)+_ ≤ _)
  rcases hc with h|h|h <;> rw [h] at hScore ⊢ <;> norm_num [nonbareRamseyCap] at hScore ⊢ <;> omega

#print axioms nine_pivot_nonedgeless_nonbare_low_extra_budget
#print axioms nine_pivot_nonedgeless_low_score
end Erdos151.Order67.RankTenJoint
