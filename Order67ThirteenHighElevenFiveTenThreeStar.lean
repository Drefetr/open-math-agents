import Order67ThirteenHighElevenFiveIsolateFinish

/-! Exact graph shape of any degree-ten high in the five-isolate branch. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open Classical

/-- Any degree-ten high has exactly three low spokes. Its seven bare high
neighbors are every other non-isolated high, and those seven form a bare
independent set. -/
theorem rank_eleven_five_eights_degree_ten_exact_three_star
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hMany : (H.filter fun y => spokes G H y = 8).card = 5)
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10) :
    spokes G H p = 3 ∧
      (∀ q ∈ H \ (H.filter fun y => spokes G H y = 8), q ≠ p → Bare G p q) ∧
      (∀ q ∈ H \ (H.filter fun y => spokes G H y = 8),
        ∀ r ∈ H \ (H.filter fun y => spokes G H y = 8),
          q ≠ p → r ≠ p → q ≠ r → ¬ Bare G q r) := by
  let U := H.filter fun y => spokes G H y = 8
  let B := ManyHigh.bareRow G p
  let A := H \ (U ∪ {p})
  have hB : G.IsIndepSet B := TwelveHighUpper.bare_row_independent p
  have hpNotB : p ∉ B := by
    intro hpB
    exact ((mem_filter.mp hpB).2.1).ne rfl
  have hpNotU : p ∉ U := by
    intro hpU
    have hp8 := (mem_filter.mp hpU).2
    have hExact := rank_eleven_five_eights_grade_eight c hH hAlpha hMany hpH hp8
    omega
  have hBU : B ∩ U = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro q hq
    exact (rank_eleven_five_eights_no_ordinary_high_edge c hH hAlpha hMany
      (mem_filter.mp (mem_inter.mp hq).2).1 (mem_filter.mp (mem_inter.mp hq).2).2
      hpH ((mem_filter.mp (mem_inter.mp hq).1).2.1.symm)).elim
  have hCut := (ManyHigh.bare_row_cut (G := G) (H := H) p).1
  change (B ∩ H).card + spokes G H p = bareDegree G p at hCut
  have hAcard : A.card = 7 := by
    have hUsub : U ⊆ H := filter_subset _ _
    have hUnionSub : U ∪ {p} ⊆ H := union_subset hUsub (singleton_subset_iff.mpr hpH)
    have hDisj : Disjoint U {p} := by
      apply Finset.disjoint_left.mpr
      intro q hqU hqp
      have hqEq : q = p := mem_singleton.mp hqp
      subst q
      exact hpNotU hqU
    have hUnionCard : (U ∪ {p}).card = 6 := by
      rw [card_union_of_disjoint hDisj, hMany, card_singleton]
    have hInter : H ∩ (U ∪ {p}) = U ∪ {p} := inter_eq_right.mpr hUnionSub
    have hPart := card_sdiff_add_card_inter H (U ∪ {p})
    change (H \ (U ∪ {p})).card + (H ∩ (U ∪ {p})).card = H.card at hPart
    rw [hInter, hUnionCard, hH] at hPart
    simpa [A] using hPart
  have hWidthUpper : (B ∩ H).card ≤ 7 := by
    have hSub : B ∩ H ⊆ A := by
      intro q hq
      have hqNotU : q ∉ U := by
        intro hqU
        have : q ∈ B ∩ U := mem_inter.mpr ⟨(mem_inter.mp hq).1, hqU⟩
        rw [hBU] at this
        exact Finset.notMem_empty q this
      have hqNe : q ≠ p := by
        intro hEq
        subst q
        exact hpNotB (mem_inter.mp hq).1
      have hNotUnion : q ∉ U ∪ {p} := by
        intro hUnion
        rcases mem_union.mp hUnion with hqU | hqp
        · exact hqNotU hqU
        · exact hqNe (mem_singleton.mp hqp)
      exact mem_sdiff.mpr ⟨(mem_inter.mp hq).2,
        hNotUnion⟩
    exact (card_le_card hSub).trans (by rw [hAcard])
  have hSpokesLower : 3 ≤ spokes G H p := by omega
  have hSpokesUpper : spokes G H p ≤ 4 :=
    rank_eleven_five_eights_degree_ten_spokes_le_four c hH hAlpha hMany hpH hp10
  have hSpokes : spokes G H p = 3 := by
    by_contra hne
    have hFour : spokes G H p = 4 := by omega
    exact rank_eleven_five_eights_no_ten_four c hH hAlpha hMany hpH hp10 hFour
  have hWidth : (B ∩ H).card = 7 := by omega
  have hAllPeers (q : Fin 67) (hq : q ∈ H \ U) (hqNe : q ≠ p) : Bare G p q := by
    have hqH := (mem_sdiff.mp hq).1
    have hqNotU := (mem_sdiff.mp hq).2
    have hqB : q ∈ B := by
      by_contra hqNotB
      have hqNotInter : q ∉ B ∩ H := fun h => hqNotB (mem_inter.mp h).1
      have hInsert : insert q (B ∩ H) ⊆ A := by
        intro x hx
        rcases mem_insert.mp hx with hEq | hx
        · subst x
          have hNotUnion : q ∉ U ∪ {p} := by
            intro hUnion
            rcases mem_union.mp hUnion with hqU | hqp
            · exact hqNotU hqU
            · exact hqNe (mem_singleton.mp hqp)
          exact mem_sdiff.mpr ⟨hqH, hNotUnion⟩
        · have hxNotU : x ∉ U := by
            intro hxU
            have : x ∈ B ∩ U := mem_inter.mpr ⟨(mem_inter.mp hx).1, hxU⟩
            rw [hBU] at this
            exact Finset.notMem_empty x this
          have hxNe : x ≠ p := by
            intro hEq
            subst x
            exact hpNotB (mem_inter.mp hx).1
          have hxNotUnion : x ∉ U ∪ {p} := by
            intro hUnion
            rcases mem_union.mp hUnion with hxU | hxp
            · exact hxNotU hxU
            · exact hxNe (mem_singleton.mp hxp)
          exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2, hxNotUnion⟩
      have hCard := card_le_card hInsert
      rw [card_insert_of_notMem hqNotInter, hWidth, hAcard] at hCard
      omega
    exact (mem_filter.mp hqB).2
  refine ⟨hSpokes, hAllPeers, ?_⟩
  intro q hq r hr hqNe hrNe hqr
  intro hqrBare
  have hqBare := hAllPeers q hq hqNe
  have hrBare := hAllPeers r hr hrNe
  have hqB : q ∈ B := mem_filter.mpr ⟨mem_univ q, hqBare⟩
  have hrB : r ∈ B := mem_filter.mpr ⟨mem_univ r, hrBare⟩
  exact (hB hqB hrB hqr hqrBare.1).elim

#print axioms rank_eleven_five_eights_degree_ten_exact_three_star

end Erdos151.Order67
