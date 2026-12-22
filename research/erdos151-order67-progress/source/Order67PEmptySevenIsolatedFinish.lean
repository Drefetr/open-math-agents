import Order67PEmptySevenIsolatedHolders
import Order67PEmptyLowIndependence
import Order67PEmptyEightIsolation

/-! The weighted private-holder contradiction for seven isolated eight-spoke highs. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open AtMostFiveHigh (lows fiber fiber_contact fiber_card_le_two ordinaryContacts
  enlargesIn induced_local_of_no_enlargement low_holder_seen oneContact sum_fiber_sizes)
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
private theorem weighted_row_contradiction
    {G : SimpleGraph (Fin 67)} {H C U : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hC : G.IsIndepSet C) (hC8 : C.card = 8)
    (hCL : C ⊆ lows H) (hOther : (H \ U).card ≤ 6)
    (hPure : ∀ x ∈ U, ∀ a ∈ C, G.Adj x a → Bare G x a)
    (hDegree : ∀ a ∈ C, G.degree a ≤ 13)
    {u : Fin 67} (hu : u ∈ H) (hCenter : ∀ a ∈ C, G.Adj u a)
    (hNoLow : ¬ enlargesIn G C (lows H))
    (hMeet : ∀ v ∈ H, ∀ I ⊆ lows H, G.IsIndepSet I → I.card = 8 →
      7 ≤ (C ∩ I).card → 0 < ordinaryContacts G I v)
    (hNoTriple : ∀ a ∈ C, ∀ T ⊆ fiber G C H a, T.card = 3 → G.IsIndepSet T → False)
    (hNonbare : ∀ a ∈ C, ∀ x ∈ fiber G C H a, ∀ y ∈ fiber G C H a,
      x ≠ y → ¬ Bare G x a → ¬ Bare G y a → G.Adj x y) : False := by
  let W := lows H \ C
  let P (a : Fin 67) := fiber G C W a
  let F (a : Fin 67) := fiber G C H a
  let B (a : Fin 67) := (F a).filter (fun v => ¬ Bare G v a)
  let E (a : Fin 67) := (F a).filter (fun v => Bare G v a)
  obtain ⟨hDomLow,hClique⟩ := induced_local_of_no_enlargement hC hCL hNoLow
  have hCross (a : Fin 67) (ha : a ∈ C) (v : Fin 67) (hv : v ∈ F a)
      (x : Fin 67) (hx : x ∈ P a) : G.Adj v x :=
    low_holder_seen hC hCL hC8 ha hv hx (hMeet v (mem_filter.mp hv).1)
  have hBareMiss {a x y : Fin 67} (hx : Bare G x a) (hy : y ∈ F a) :
      ¬ G.Adj x y :=
    fun h => hx.2 ⟨y,h.symm,(fiber_contact hy).2⟩
  have hWeighted (a : Fin 67) (ha : a ∈ C) :
      2 * ((P a).card + (F a).card) ≤ 4 + (B a).card := by
    have hBClique : G.IsClique (B a : Set (Fin 67)) := by
      intro x hx y hy hxy
      exact hNonbare a ha x (mem_filter.mp hx).1 y (mem_filter.mp hy).1 hxy
        (mem_filter.mp hx).2 (mem_filter.mp hy).2
    have hB2 : (B a).card ≤ 2 := by
      by_contra! hLarge
      obtain ⟨T,hT,hT3⟩ := exists_subset_card_eq (show 3 ≤ (B a).card by omega)
      have hTri : G.IsNClique 3 T := ⟨hBClique.subset (coe_subset.mpr hT),hT3⟩
      exact hG _ (hTri.insert (a := a) fun x hx =>
        (fiber_contact (mem_filter.mp (hT hx)).1).2.symm)
    by_cases hp : (P a).Nonempty
    · obtain ⟨p,hp⟩ := hp
      have hFB : F a ⊆ B a := by
        intro x hx
        refine mem_filter.mpr ⟨hx,?_⟩
        intro hb
        exact hb.2 ⟨p,(hCross a ha x hx p hp).symm,(fiber_contact hp).2⟩
      have hUnion : P a ∪ F a ⊆ fiber G C (W ∪ H) a := by
        intro x hx
        rcases mem_union.mp hx with hx | hx
        · exact mem_filter.mpr ⟨mem_union_left _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
        · exact mem_filter.mpr ⟨mem_union_right _ (mem_filter.mp hx).1,(mem_filter.mp hx).2⟩
      have hUC : G.IsClique ((P a ∪ F a : Finset (Fin 67)) : Set (Fin 67)) := by
        intro x hx y hy hxy
        rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
        · exact hClique a ha hx hy hxy
        · exact (hCross a ha y hy x hx).symm
        · exact hCross a ha x hx y hy
        · exact hBClique (hFB hx) (hFB hy) hxy
      have hFull : G.IsClique (fiber G C (W ∪ H) a : Set (Fin 67)) := by
        intro x hx y hy hxy
        have hm {z : Fin 67} (hz : z ∈ fiber G C (W ∪ H) a) : z ∈ P a ∪ F a := by
          obtain ⟨hzW,hzC⟩ := mem_filter.mp hz
          exact (mem_union.mp hzW).elim
            (fun h => mem_union_left _ (mem_filter.mpr ⟨h,hzC⟩))
            (fun h => mem_union_right _ (mem_filter.mpr ⟨h,hzC⟩))
        exact hUC (hm hx) (hm hy) hxy
      have hc := (card_le_card hUnion).trans (fiber_card_le_two hG hFull)
      have hDis : Disjoint (P a) (F a) := disjoint_left.mpr fun x hx hy =>
        (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2 (mem_filter.mp hy).1
      rw [card_union_of_disjoint hDis] at hc
      omega
    · have hP0 : (P a).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hp)
      have hEB : E a ∪ B a = F a := by
        ext x
        simp only [E,B,mem_union,mem_filter]
        by_cases h : Bare G x a <;> simp [h]
      have hED : Disjoint (E a) (B a) := disjoint_left.mpr fun x hx hy =>
        (mem_filter.mp hy).2 (mem_filter.mp hx).2
      have hSplit : (E a).card + (B a).card = (F a).card := by
        rw [← card_union_of_disjoint hED,hEB]
      have hEI : G.IsIndepSet (E a) :=
        fun x hx y hy _ => hBareMiss (mem_filter.mp hx).2 (mem_filter.mp hy).1
      have hEF : E a ⊆ F a := filter_subset _ _
      have hE2 : (E a).card ≤ 2 := by
        by_contra! hb
        obtain ⟨T,hT,hT3⟩ := exists_subset_card_eq (show 3 ≤ (E a).card by omega)
        exact hNoTriple a ha T (hT.trans hEF) hT3 (hEI.mono (coe_subset.mpr hT))
      by_cases hb : (B a).Nonempty
      · obtain ⟨v,hv⟩ := hb
        have hE1 : (E a).card ≤ 1 := by
          by_contra! he
          obtain ⟨T,hT,hT2⟩ := exists_subset_card_eq (show 2 ≤ (E a).card by omega)
          have hvT : v ∉ T := fun h => (mem_filter.mp hv).2 (mem_filter.mp (hT h)).2
          have hTI : G.IsIndepSet (insert v T : Finset (Fin 67)) :=
            indep_insert_of_misses (hEI.mono (coe_subset.mpr hT)) fun y hy h =>
              hBareMiss (mem_filter.mp (hT hy)).2 (mem_filter.mp hv).1 h.symm
          exact hNoTriple a ha _ (insert_subset (mem_filter.mp hv).1 (hT.trans hEF))
            (by rw [card_insert_of_notMem hvT,hT2]) hTI
        omega
      · have hB0 : (B a).card = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hb)
        omega
  have hDom (v : Fin 67) (hv : v ∉ C) : ∃ a ∈ C, G.Adj v a := by
    have hp : 0 < ordinaryContacts G C v := by
      by_cases hvH : v ∈ H
      · exact hMeet v hvH C hCL hC hC8 (by simp [hC8])
      · exact hDomLow v (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hvH⟩,hv⟩)
    obtain ⟨a,ha⟩ := card_pos.mp hp
    exact ⟨a,(mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hPrivate := dominating_eight_private_holders hC8 hC
    (fun hc => (mem_sdiff.mp (hCL hc)).2 hu) hDom hCenter hDegree
  change 20 ≤ (oneContact G C (univ \ C)).card at hPrivate
  have hCover : oneContact G C (univ \ C) ⊆ oneContact G C W ∪ oneContact G C H := by
    intro v hv
    obtain ⟨hvOut,hvOne⟩ := mem_filter.mp hv
    by_cases hvH : v ∈ H
    · exact mem_union_right _ (mem_filter.mpr ⟨hvH,hvOne⟩)
    · exact mem_union_left _ (mem_filter.mpr
        ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,hvH⟩,(mem_sdiff.mp hvOut).2⟩,hvOne⟩)
  have hCoverCard := (card_le_card hCover).trans (card_union_le _ _)
  have hBSub (a : Fin 67) (ha : a ∈ C) : B a ⊆ fiber G C (H \ U) a := by
    intro x hx
    obtain ⟨hxF,hxNot⟩ := mem_filter.mp hx
    obtain ⟨hxH,hxC⟩ := mem_filter.mp hxF
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxH,fun hxU =>
      hxNot (hPure x hxU a ha (fiber_contact hxF).2)⟩,hxC⟩
  have hBSum : (∑ a ∈ C, (B a).card) ≤ 6 := by
    calc
      _ ≤ ∑ a ∈ C, (fiber G C (H \ U) a).card := sum_le_sum fun a ha =>
        card_le_card (hBSub a ha)
      _ = (oneContact G C (H \ U)).card := sum_fiber_sizes G C (H \ U)
      _ ≤ (H \ U).card := card_le_card (filter_subset _ _)
      _ ≤ 6 := hOther
  have hCap := sum_le_sum hWeighted
  change (∑ a ∈ C, 2 * ((fiber G C W a).card + (fiber G C H a).card)) ≤
    ∑ a ∈ C, (4 + (B a).card) at hCap
  rw [← mul_sum,sum_add_distrib,sum_fiber_sizes,sum_fiber_sizes,
    sum_add_distrib,sum_const,smul_eq_mul,hC8] at hCap
  omega

open Classical in
theorem noP_seven_isolated_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v) : False := by
  let U := H.filter fun v => spokes G H v = 8
  have hU : U ⊆ H := filter_subset _ _
  have hU7 : U.card = 7 := hCount
  have hOther : (H \ U).card ≤ 6 := by rw [card_sdiff_of_subset hU,hH,hU7]
  obtain ⟨u,hu⟩ := card_pos.mp (by omega : 0 < U.card)
  obtain ⟨huH,hu8⟩ := mem_filter.mp hu
  let C := (lows H).filter (Bare G u)
  have hC8 : C.card = 8 := hu8
  have hCL : C ⊆ lows H := filter_subset _ _
  have hCI : G.IsIndepSet C := by
    intro x hx y hy _ hxy
    exact (mem_filter.mp hx).2.2 ⟨y,(mem_filter.mp hy).2.1.symm,hxy.symm⟩
  have hNoLow : ¬ enlargesIn G C (lows H) := by
    rintro ⟨I,hIL,hI,hLarger,_⟩
    have hEight := noP_low_independent_card_le_eight hG hNo14 hH hLow hSpokes hAlpha hP hI hIL
    omega
  have hNoSafe : ¬ ∃ S : Finset (Fin 67), 14 ≤ S.card ∧ Safe G S :=
    fun ⟨S,hSize,hSafe⟩ => by have := hNo14 S hSafe; omega
  obtain ⟨hMeet,hNoTriple,hNonbare⟩ := noP_seven_isolated_row_holder_constraints
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso huH hu8
  exact weighted_row_contradiction hG hCI hC8 hCL hOther
    (fun x hx a ha hxa => noP_eight_spoke_low_purity hG hNo14 hH hLow hSpokes
      hAlpha hP x (mem_filter.mp hx).1 (mem_filter.mp hx).2 a (mem_sdiff.mp (hCL ha)).2 hxa)
    (fun x _ => degree_le_thirteen_of_no_safe_fourteen hG hNoSafe x) huH
    (fun x hx => (mem_filter.mp hx).2.1) hNoLow hMeet hNoTriple hNonbare

#print axioms noP_seven_isolated_impossible

open Classical in
theorem noP_seven_no_mixed_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 7)
    (hNoMixed : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H,
      spokes G H v ≠ 8 → ¬ G.Adj u v) : False :=
  noP_seven_isolated_impossible hG hNo14 hH hLow hSpokes hAlpha hP hCount
    (noP_seven_or_eight_no_mixed_implies_isolated hG hNo14 hH hLow hSpokes
      hAlpha hP (by omega) (by omega) hNoMixed)

#print axioms noP_seven_no_mixed_impossible

end Erdos151.Order67.ThirteenHighThirteen
