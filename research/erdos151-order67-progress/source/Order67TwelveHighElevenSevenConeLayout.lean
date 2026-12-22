import Order67TwelveHighElevenSevenConeNonpure
import Order67TwelveHighUpperIsolation

/-! The two possible private-fiber distributions in the grade-eight seven-spoke cone. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open AtMostFiveHigh (fiber fiber_private oneContact sum_fiber_sizes swap_two four_clique_absurd
  enlargesIn induced_local_of_no_enlargement swap_one fiber_card_le_two
  induced_incidence_bound ordinaryContacts)
open ElevenHighThirteen (lows spokes)
open ManyHigh (bareRow)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
noncomputable def coneFiber (G : SimpleGraph (Fin 67)) (v a : Fin 67) : Finset (Fin 67) :=
  fiber G (bareRow G v) (univ \ bareRow G v) a

open Classical in
theorem cone_fiber_private {v a x : Fin 67} (hx : x ∈ coneFiber G v a) :
    OrdinaryPrivateAt G (bareRow G v) a x := fiber_private hx (mem_sdiff.mp (mem_filter.mp hx).1).2

open Classical in
theorem cone_fiber_disjoint {v a b : Fin 67} (hne : a ≠ b) : Disjoint (coneFiber G v a) (coneFiber G v b) :=
  disjoint_left.mpr fun _ ha hb => hne (singleton_inj.mp ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2))

open Classical in
theorem pure_cone_fiber_isolated {v a x y : Fin 67}
    (hx : x ∈ coneFiber G v a) (hy : y ∈ coneFiber G v a) (hPure : Pure G x) : ¬ G.Adj x y :=
  fun he => (hPure a (cone_fiber_private hx).2.1).2 ⟨y, he.symm, (cone_fiber_private hy).2.1⟩

open Classical in
theorem SevenContext.nonpure_low_cone_pair_adjacent (c : SevenContext G H) {v p a x y : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hCone : ConeGeometry G H v p)
    (ha : a ∈ bareRow G v) (hap : a ≠ p) (hxH : x ∈ H) (hyH : y ∈ H)
    (hx : OrdinaryPrivateAt G (bareRow G v) a x) (hy : OrdinaryPrivateAt G (bareRow G v) a y)
    (hxy : x ≠ y) (hxP : x ∉ pureHighs G H) (hyP : y ∉ pureHighs G H) : G.Adj x y := by
  by_cases hp13 : G.degree p = 13
  · exact c.nonpure_cone_pair_impossible_of_degree_thirteen hv hv8 hv7 hCone hp13 ha hap hxH hyH hx hy hxy hxP hyP
  by_contra hMiss
  obtain ⟨_, _, hPCap, hSmall, _⟩ := c.grade_eight_seven_cone_pure_cap hv hv8 hv7 hCone
  have hpMax := (c.toContext.seven_upper c.spokesCap).degree_le_thirteen p
  have hP2 := hSmall (by omega)
  have hp8 := c.grade_eight_seven_mate_grade_le_eight hv hv8 hv7 hCone
  have hx9 : bareDegree G x ≤ 9 := by
    have hTop := c.highGrade x hxH
    have hNot : bareDegree G x ≠ 10 := fun he => hxP (mem_filter.mpr ⟨hxH, c.grade_ten_pure_of_pure_cap hPCap hxH he⟩)
    omega
  have hy9 : bareDegree G y ≤ 9 := by
    have hTop := c.highGrade y hyH
    have hNot : bareDegree G y ≠ 10 := fun he => hyP (mem_filter.mpr ⟨hyH, c.grade_ten_pure_of_pure_cap hPCap hyH he⟩)
    omega
  obtain ⟨I, ⟨hI⟩⟩ := c.cone_low_pair_successor hv hv8 hv7 hCone hp8 hPCap ha hap hxH hyH hx hy hxy hMiss hx9 hy9
  have hpA : p ∈ bareRow G v := hCone.row.symm ▸ mem_insert_self _ _
  obtain ⟨a',b',hne,hA,hB,hAP,hBP,_,_,_,_⟩ := c.two_nonpure_cone_pair_partners hv hv8 hv7 hCone hp8
    (fun h => hx.1 (by simpa [h] using hpA)) (fun h => hy.1 (by simpa [h] using hpA)) hxy hxP hyP hI
  have hpI : p ∈ I := (mem_inter.mp (hI.held (mem_insert_self _ _))).1
  have hvI : v ∉ I := fun h => hI.indep h hpI hCone.mate_bare.1.ne hCone.mate_bare.1
  have hvP : v ∈ pureHighs G H := mem_filter.mpr ⟨hv, c.grade_eight_seven_pure hv hv8 hv7⟩
  have hva : v ≠ a' := fun h => hvI (h.symm ▸ (mem_inter.mp (mem_sdiff.mp hA).1).1)
  have hvb : v ≠ b' := fun h => hvI (h.symm ▸ (mem_inter.mp (mem_sdiff.mp hB).1).1)
  have hSub : ({v,a',b'} : Finset (Fin 67)) ⊆ pureHighs G H :=
    insert_subset hvP (insert_subset hAP (singleton_subset_iff.mpr hBP))
  have hBig := card_le_card hSub
  simp [hva, hvb, hne] at hBig
  omega

open Classical in
theorem ConeGeometry.fiber_four_is_high {v p a : Fin 67} (hCone : ConeGeometry G H v p)
    (hG : G.CliqueFree 4) (ha : a ∈ bareRow G v) (hSize : 4 ≤ (coneFiber G v a).card) :
    coneFiber G v a ⊆ H := by
  intro x hx
  by_contra hxH
  let F := coneFiber G v a
  have hT3 : 3 ≤ (F.erase x).card := by rw [card_erase_of_mem hx]; omega
  obtain ⟨T, hTF, hT3⟩ := exists_subset_card_eq hT3
  have hT : G.IsIndepSet T := by
    intro y hy z hz hNe he
    have hyF := mem_of_mem_erase (hTF hy)
    have hzF := mem_of_mem_erase (hTF hz)
    have hxP := cone_fiber_private hx
    have hyP := cone_fiber_private hyF
    have hzP := cone_fiber_private hzF
    exact four_clique_absurd hG hyP.2.1.symm hzP.2.1.symm he hxP.2.1
      (hCone.mixed_adjacent a ha x y hxP hyP hxH (ne_of_mem_erase (hTF hy)).symm)
      (hCone.mixed_adjacent a ha x z hxP hzP hxH (ne_of_mem_erase (hTF hz)).symm)
  exact hCone.no_triple a ha T hT3 (fun w hw => cone_fiber_private (mem_of_mem_erase (hTF hw))) hT

open Classical in
theorem ConeGeometry.gainful_fiber_has_two_highs {v p a : Fin 67} (hCone : ConeGeometry G H v p)
    (hG : G.CliqueFree 4) (ha : a ∈ bareRow G v) (hSize : 3 ≤ (coneFiber G v a).card) :
    2 ≤ (coneFiber G v a ∩ H).card := by
  by_contra! hFew
  let O := univ \ bareRow G v
  have hCl : G.IsClique (coneFiber G v a : Finset (Fin 67)) := by
    intro x hx y hy hne
    by_cases hxH : x ∈ H
    · by_cases hyH : y ∈ H
      · have hSub : ({x,y} : Finset (Fin 67)) ⊆ coneFiber G v a ∩ H :=
          insert_subset (mem_inter.mpr ⟨hx,hxH⟩) (singleton_subset_iff.mpr (mem_inter.mpr ⟨hy,hyH⟩))
        have h := card_le_card hSub
        simp [hne] at h
        omega
      · exact (hCone.mixed_adjacent a ha y x (cone_fiber_private hy) (cone_fiber_private hx) hyH hne.symm).symm
    · exact hCone.mixed_adjacent a ha x y (cone_fiber_private hx) (cone_fiber_private hy) hxH hne
  have hCap := fiber_card_le_two (W := O) hG hCl
  have hCap' : (coneFiber G v a).card ≤ 2 := by simpa [O, coneFiber] using hCap
  omega

open Classical in
theorem SevenContext.gainful_low_cone_fiber (c : SevenContext G H) {v p a : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hCone : ConeGeometry G H v p)
    (ha : a ∈ bareRow G v) (hap : a ≠ p) (hLarge : 3 ≤ (coneFiber G v a).card) :
    ∃ q x y, q ≠ x ∧ q ≠ y ∧ x ≠ y ∧ coneFiber G v a = {q,x,y} ∧
      q ∈ pureHighs G H ∧ x ∈ H \ pureHighs G H ∧ y ∈ H \ pureHighs G H ∧ G.Adj x y := by
  let P := pureHighs G H
  let F := coneFiber G v a
  have hExists : (F ∩ P).Nonempty := by
    by_contra hNone
    have hNo (w : Fin 67) (hw : w ∈ F) : w ∉ P := fun he => hNone ⟨w, mem_inter.mpr ⟨hw, he⟩⟩
    have hCl : G.IsClique (F : Finset (Fin 67)) := by
      intro x hx y hy hne
      by_cases hxH : x ∈ H
      · by_cases hyH : y ∈ H
        · exact c.nonpure_low_cone_pair_adjacent hv hv8 hv7 hCone ha hap hxH hyH
            (cone_fiber_private hx) (cone_fiber_private hy) hne (hNo x hx) (hNo y hy)
        · exact (hCone.mixed_adjacent a ha y x (cone_fiber_private hy) (cone_fiber_private hx) hyH hne.symm).symm
      · exact hCone.mixed_adjacent a ha x y (cone_fiber_private hx) (cone_fiber_private hy) hxH hne
    have hCap := fiber_card_le_two c.fourFree hCl
    change F.card ≤ 2 at hCap
    change 3 ≤ F.card at hLarge
    omega
  obtain ⟨q, hq⟩ := hExists
  obtain ⟨hqF, hqP⟩ := mem_inter.mp hq
  have hCap := (TwelveHighUpper.private_fiber_pure_and_nonpure_bounds c.fourFree
    (show P ⊆ H from filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
    hCone.mixed_adjacent hCone.no_triple ha).2 (show (F ∩ P).Nonempty from ⟨q,hq⟩)
  change F.card ≤ 3 at hCap
  have hAll (x : Fin 67) (hx : x ∈ F) : x ∈ H := by
    by_contra hxH
    have hNe : x ≠ q := fun he => hxH (he.symm ▸ (mem_filter.mp hqP).1)
    exact pure_cone_fiber_isolated hqF hx (mem_filter.mp hqP).2
      (hCone.mixed_adjacent a ha x q (cone_fiber_private hx) (cone_fiber_private hqF) hxH hNe).symm
  have hRest : (F.erase q).card = 2 := by rw [card_erase_of_mem hqF]; change 3 ≤ F.card at hLarge; omega
  obtain ⟨x,y,hxy,hEq⟩ := card_eq_two.mp hRest
  have hxF : x ∈ F.erase q := by rw [hEq]; exact mem_insert_self _ _
  have hyF : y ∈ F.erase q := by rw [hEq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hqx := (ne_of_mem_erase hxF).symm
  have hqy := (ne_of_mem_erase hyF).symm
  have hFEq : F = {q,x,y} := by rw [← hEq, insert_erase hqF]
  have hEdge : G.Adj x y := by
    by_contra hMiss
    have hInd : G.IsIndepSet F := by
      rw [hFEq]
      apply indep_insert_of_misses
      · exact indep_insert_of_misses (by simp) (fun _ ht => (mem_singleton.mp ht).symm ▸ hMiss)
      · intro w hw
        exact pure_cone_fiber_isolated hqF (by
          change w ∈ F
          rw [hFEq]
          exact mem_insert_of_mem hw) (mem_filter.mp hqP).2
    exact hCone.no_triple a ha F (le_antisymm hCap hLarge) (fun w hw => cone_fiber_private hw) hInd
  refine ⟨q,x,y,hqx,hqy,hxy,hFEq,hqP,?_,?_,hEdge⟩
  · exact mem_sdiff.mpr ⟨hAll x (mem_of_mem_erase hxF), fun hxP =>
      pure_cone_fiber_isolated (mem_of_mem_erase hxF) (mem_of_mem_erase hyF) (mem_filter.mp hxP).2 hEdge⟩
  · exact mem_sdiff.mpr ⟨hAll y (mem_of_mem_erase hyF), fun hyP =>
      pure_cone_fiber_isolated (mem_of_mem_erase hyF) (mem_of_mem_erase hxF) (mem_filter.mp hyP).2 hEdge.symm⟩

open Classical in
noncomputable def coneGainfulAnchors (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) (v : Fin 67) : Finset (Fin 67) :=
  ((lows H).filter (Bare G v)).filter fun a => 3 ≤ (coneFiber G v a).card

open Classical in
theorem SevenContext.seven_cone_layout (c : SevenContext G H) {v p : Fin 67}
    (hv : v ∈ H) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7) (hCone : ConeGeometry G H v p) :
    G.degree p = 13 ∧ coneFiber G v p ⊆ H \ pureHighs G H ∧
    (((coneGainfulAnchors G H v).card = 1 ∧ (coneFiber G v p).card = 5) ∨
      ((coneGainfulAnchors G H v).card = 2 ∧ (coneFiber G v p).card = 4)) := by
  let A := bareRow G v
  let C := (lows H).filter (Bare G v)
  let Q := coneGainfulAnchors G H v
  let P := pureHighs G H
  let O := univ \ A
  let F := coneFiber G v
  let N (a : Fin 67) := fiber G A (O ∩ H) a
  have hp := hCone.mate_mem
  have hpA : p ∈ A := by
    change p ∈ bareRow G v
    rw [hCone.row]
    exact mem_insert_self _ _
  have hpC : p ∉ C := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 hp
  have hC7 : C.card = 7 := hv7
  have hCS : C ⊆ A := by
    change C ⊆ bareRow G v
    rw [hCone.row]
    intro x hx
    exact mem_insert_of_mem hx
  have hLow (a : Fin 67) (ha : a ∈ C) : a ≠ p := fun he => hpC (he ▸ ha)
  have hQF (a : Fin 67) (ha : a ∈ Q) : (F a).card = 3 ∧ F a ⊆ H := by
    obtain ⟨haC, haF⟩ := mem_filter.mp ha
    obtain ⟨q,x,y,hqx,hqy,hxy,hEq,hq,hx,hy,_⟩ := c.gainful_low_cone_fiber hv hv8 hv7 hCone
      (hCS haC) (hLow a haC) haF
    constructor
    · change (coneFiber G v a).card = 3
      rw [hEq]
      simp [hqx,hqy,hxy]
    · change coneFiber G v a ⊆ H
      rw [hEq]
      exact insert_subset (mem_filter.mp hq).1 (insert_subset (mem_sdiff.mp hx).1
        (singleton_subset_iff.mpr (mem_sdiff.mp hy).1))
  have hLowWeight (a : Fin 67) (ha : a ∈ C) : (F a).card ≤ 2 + (if a ∈ Q then 1 else 0) := by
    by_cases hQ : a ∈ Q
    · simp [hQ, (hQF a hQ).1]
    · have hNot : ¬ 3 ≤ (F a).card := fun h => hQ (mem_filter.mpr ⟨ha,h⟩)
      simp only [hQ, if_false, add_zero]
      omega
  have hQSub : Q ⊆ C := filter_subset _ _
  have hLo := sum_le_sum hLowWeight
  rw [sum_add_distrib, sum_const, smul_eq_mul, hC7, ← sum_filter, sum_const, smul_eq_mul, mul_one] at hLo
  have hQEq : C.filter (· ∈ Q) = Q := eq_of_subset_of_card_le (fun _ h => (mem_filter.mp h).2)
    (card_le_card fun _ h => mem_filter.mpr ⟨hQSub h,h⟩)
  rw [hQEq] at hLo
  have hSummation : (F p).card + ∑ a ∈ C, (F a).card = (oneContact G A O).card := by
    have hIns : (∑ a ∈ insert p C, (F a).card) = (F p).card + ∑ a ∈ C, (F a).card :=
      sum_insert (s := C) (f := fun a => (F a).card) hpC
    rw [← hIns, ← show A = insert p C from hCone.row]
    exact sum_fiber_sizes G A O
  have hInc := hCone.incidence
  change 33 ≤ G.degree p + (oneContact G A O).card at hInc
  have hpD := (c.toContext.seven_upper c.spokesCap).degree_le_thirteen p
  have hpF := hCone.fiber_card_le_five c.fourFree hpA
  change (F p).card ≤ 5 at hpF
  have hGain : 6 ≤ Q.card + (F p).card := by omega
  have hHighTotal : (oneContact G A (O ∩ H)).card ≤ 10 := by
    have hSub : oneContact G A (O ∩ H) ⊆ (H.erase p).erase v := by
      intro w hw
      obtain ⟨hwO, hwH⟩ := mem_inter.mp (mem_filter.mp hw).1
      have hwp : w ≠ p := fun h => (mem_sdiff.mp hwO).2 (h.symm ▸ hpA)
      have hwv : w ≠ v := by
        intro he
        subst w
        have hCount : (A.filter (G.Adj v)).card = 1 := (mem_filter.mp hw).2
        have hAll : A.filter (G.Adj v) = A := filter_eq_self.mpr (fun _ (h : _ ∈ A) => (mem_filter.mp h).2.1)
        rw [hAll, show A.card = 8 from hv8] at hCount
        omega
      exact mem_erase.mpr ⟨hwv, mem_erase.mpr ⟨hwp, hwH⟩⟩
    have h := card_le_card hSub
    rw [card_erase_of_mem (mem_erase.mpr ⟨hCone.mate_bare.1.ne,hv⟩), card_erase_of_mem hp, c.twelve] at h
    exact h
  have hNPart (a : Fin 67) : N a = F a ∩ H := by
    ext w
    simp only [N,F,coneFiber,fiber,mem_filter,mem_inter]
    tauto
  have hNAt (a : Fin 67) (ha : a ∈ Q) : (N a).card = 3 := by
    obtain ⟨hCard, hSub⟩ := hQF a ha
    rw [hNPart, inter_eq_left.mpr hSub, hCard]
  have hQSum : (∑ a ∈ Q, (N a).card) = 3 * Q.card := by
    rw [sum_congr rfl hNAt]
    simp [Nat.mul_comm]
  have hSub := sum_le_sum_of_subset_of_nonneg (f := fun a => (N a).card) hQSub (fun _ _ _ => Nat.zero_le _)
  have hAll : (N p).card + ∑ a ∈ C, (N a).card = (oneContact G A (O ∩ H)).card := by
    have hIns : (∑ a ∈ insert p C, (N a).card) = (N p).card + ∑ a ∈ C, (N a).card :=
      sum_insert (s := C) (f := fun a => (N a).card) hpC
    rw [← hIns, ← show A = insert p C from hCone.row]
    exact sum_fiber_sizes G A (O ∩ H)
  have hQ2 : Q.card ≤ 2 := by
    by_contra! hMore
    have hQ3 : Q.card = 3 := by omega
    have hP3 : 3 ≤ (F p).card := by omega
    have hTwo := hCone.gainful_fiber_has_two_highs c.fourFree hpA hP3
    change 2 ≤ (F p ∩ H).card at hTwo
    rw [← hNPart] at hTwo
    omega
  have hP4 : 4 ≤ (F p).card := by omega
  have hFpH := hCone.fiber_four_is_high c.fourFree hpA hP4
  have hNFull : (N p).card = (F p).card := by rw [hNPart, inter_eq_left.mpr hFpH]
  have hFpPure : F p ⊆ H \ P := by
    intro w hw
    refine mem_sdiff.mpr ⟨hFpH hw, ?_⟩
    intro hwP
    have hCap := (TwelveHighUpper.private_fiber_pure_and_nonpure_bounds c.fourFree
      (show P ⊆ H from filter_subset _ _) (fun x hx => (mem_filter.mp hx).2)
      hCone.mixed_adjacent hCone.no_triple hpA).2 (show (F p ∩ P).Nonempty from ⟨w,mem_inter.mpr ⟨hw,hwP⟩⟩)
    change (F p).card ≤ 3 at hCap
    omega
  have hp13 : G.degree p = 13 := by omega
  have hFpCard : (F p).card = (coneFiber G v p).card := rfl
  refine ⟨hp13, hFpPure, ?_⟩
  have hQ12 : Q.card = 1 ∨ Q.card = 2 := by omega
  rcases hQ12 with h | h
  · exact Or.inl ⟨h, by omega⟩
  · exact Or.inr ⟨h, by omega⟩

#print axioms SevenContext.seven_cone_layout

end Erdos151.Order67.TwelveHighEleven
