import Order67ThirteenHighElevenUniqueThreeSpokeHubLeafEleven
import Order67ThirteenHighElevenIsolatedBudget
import Order67ThirteenHighElevenZeroUniqueGradeElevenSpokeCap
import Order67ThirteenHighElevenUniqueThreeSpokeHubTenSelected

/-! Finishes for a unique three-spoke grade-eleven hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)

private theorem sum_bareContacts_swap {G : SimpleGraph (Fin 67)}
    (A B : Finset (Fin 67)) :
    (∑ x ∈ A, bareContacts G B x) = ∑ y ∈ B, bareContacts G A y := by
  classical
  have hSymm (x y : Fin 67) : Bare G x y ↔ Bare G y x := by
    constructor
    · intro h
      exact ⟨h.1.symm, fun ⟨z,hzx,hzy⟩ => h.2 ⟨z,hzy,hzx⟩⟩
    · intro h
      exact ⟨h.1.symm, fun ⟨z,hzx,hzy⟩ => h.2 ⟨z,hzy,hzx⟩⟩
  simp only [bareContacts, card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y hy
  apply sum_congr rfl
  intro x hx
  simp [hSymm x y]

theorem rank_eleven_unique_three_spoke_hub_crossing_impossible
    {G : SimpleGraph (Fin 67)} {T R U O : Finset (Fin 67)}
    (hT : T.card = 4) (hPart : T = R ∪ U) (hDisj : Disjoint R U)
    (hR : R.card ≤ 2) (hO : O.card = R.card)
    (hRContacts : ∀ x ∈ R, bareContacts G O x = 2)
    (hUContacts : ∀ x ∈ U, 1 ≤ bareContacts G O x)
    (hUpper : ∀ y ∈ O, bareContacts G T y ≤ 2) : False := by
  have hCross := sum_bareContacts_swap (G := G) T O
  have hUpperSum : (∑ y ∈ O, bareContacts G T y) ≤ 2 * O.card := by
    calc
      _ ≤ ∑ _y ∈ O, (2 : ℕ) := sum_le_sum (fun y hy => hUpper y hy)
      _ = 2 * O.card := by simp [mul_comm]
  have hPartCard : R.card + U.card = 4 := by
    rw [hPart, card_union_of_disjoint hDisj] at hT
    exact hT
  have hLower : 2 * R.card + U.card ≤ ∑ x ∈ T, bareContacts G O x := by
    rw [hPart, sum_union hDisj]
    have hRSum : (∑ x ∈ R, bareContacts G O x) = 2 * R.card := by
      calc
        _ = ∑ _x ∈ R, (2 : ℕ) := sum_congr rfl (fun x hx => hRContacts x hx)
        _ = 2 * R.card := by simp [mul_comm]
    have hUSum : U.card ≤ ∑ x ∈ U, bareContacts G O x := by
      calc
        _ = ∑ _x ∈ U, (1 : ℕ) := by simp
        _ ≤ ∑ x ∈ U, bareContacts G O x := sum_le_sum (fun x hx => hUContacts x hx)
    omega
  rw [← hCross] at hUpperSum
  omega

open Classical in
theorem rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_omitted_profile
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hv8 : bareDegree G v = 8) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 4) (hLow : 5 ≤ bareContacts G (J \ H) v)
    (hpJ : p ∉ J) :
    let T := J ∩ H
    T.card = 4 ∧ (∀ x ∈ T, bareDegree G x = 9) ∧
      (∀ x ∈ univ \ J, x ≠ v → bareContacts G J x ≤ 2) := by
  let T := J ∩ H
  have hProfile := rank_eleven_unique_three_spoke_hub_residual c hH hAlpha hpH hp11 hp3 hUnique
  have hLoc := rank_eleven_unique_three_spoke_hub_leaf_ten_local c hH hAlpha hpH hp11 hp3
    hUnique hvH hv8 hJ hJ10 hWidth hLow
  have hFloor := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hJ10
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ x ∈ J, bareDegree G x) = effective G J +
    ∑ x ∈ univ \ J, (bareContacts G J x - 2) at hRaw
  have hvJ : v ∉ J := TwelveHighUpper.omitted_of_positive_low_contacts
    (G := G) (H := H) hJ (by omega)
  have hVLow : 3 ≤ bareContacts G J v - 2 := by
    have hh := card_le_card (filter_subset_filter (Bare G v) (sdiff_subset : J \ H ⊆ J))
    change bareContacts G (J \ H) v ≤ bareContacts G J v at hh
    omega
  have hVOut : v ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hvJ⟩
  have hExV := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) hVOut
  have hExVlo : 3 ≤ ∑ x ∈ univ \ J, (bareContacts G J x - 2) := le_trans hVLow hExV
  have hLo : 66 ≤ ∑ x ∈ J, bareDegree G x := by
    rw [hRaw]
    exact Nat.add_le_add hFloor hExVlo
  have hTEach : ∀ x ∈ T, bareDegree G x ≤ 9 := by
    intro x hx
    have hxH := (mem_inter.mp hx).2
    have hxJ := (mem_inter.mp hx).1
    have hxp : x ≠ p := by intro he; subst x; exact hpJ hxJ
    exact (hProfile.1 x hxH hxp)
  have hLEach : ∀ x ∈ J \ H, bareDegree G x ≤ 5 :=
    fun x hx => c.lowGrade x (mem_sdiff.mp hx).2
  have hCard : (J \ H).card + T.card = 10 := by
    have hh := card_sdiff_add_card_inter J H
    change (J \ H).card + T.card = J.card at hh
    rw [hJ10] at hh
    exact hh
  have hSplit := sum_sdiff (f := fun x => bareDegree G x) (show T ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hSplit
  have hSplit' : (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) =
      ∑ x ∈ J, bareDegree G x := hSplit
  have hTCap : (∑ x ∈ T, bareDegree G x) ≤ 9 * T.card := by
    calc
      _ ≤ ∑ _x ∈ T, (9 : ℕ) := sum_le_sum (fun x hx => hTEach x hx)
      _ = 9 * T.card := by simp [mul_comm]
  have hLCardCap : (∑ x ∈ J \ H, bareDegree G x) ≤ 5 * (J \ H).card := by
    calc
      _ ≤ ∑ _x ∈ J \ H, (5 : ℕ) := sum_le_sum (fun x hx => hLEach x hx)
      _ = 5 * (J \ H).card := by rw [sum_const, smul_eq_mul, mul_comm]
  have hCap : (∑ x ∈ J, bareDegree G x) ≤ 50 + 4 * T.card := by
    calc
      _ = (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ T, bareDegree G x) := hSplit'.symm
      _ ≤ 5 * (J \ H).card + 9 * T.card := Nat.add_le_add hLCardCap hTCap
      _ = 50 + 4 * T.card := by nlinarith [hCard]
  change T.card ≤ 4 at hWidth
  have hRawEq : (∑ x ∈ J, bareDegree G x) = 66 := by omega
  have hTCard : T.card = 4 := by omega
  have hLCard : (J \ H).card = 6 := by omega
  have hCapsEq : 9 * T.card + 5 * (J \ H).card = 66 := by norm_num [hTCard,hLCard]
  have hTsumEq : (∑ x ∈ T, bareDegree G x) = 9 * T.card := by
    nlinarith [hSplit', hRawEq, hLCardCap, hLCard, hTCard]
  have hHigh : ∀ x ∈ T, bareDegree G x = 9 := by
    intro x hx
    have hEq : (∑ y ∈ T, bareDegree G y) = ∑ y ∈ T, (9 : ℕ) := by
      rw [sum_const, smul_eq_mul, mul_comm, hTsumEq]
    exact ((sum_eq_sum_iff_of_le hTEach).mp hEq x hx)
  have hExEq : (∑ x ∈ univ \ J, (bareContacts G J x - 2)) = 3 := by
    rw [hRaw] at hRawEq
    change effective G J + (∑ x ∈ univ \ J, (bareContacts G J x - 2)) = 66 at hRawEq
    change 63 ≤ effective G J at hFloor
    omega
  have hExTight : bareContacts G J v - 2 = 3 := by omega
  have hNoEx (x : Fin 67) (hx : x ∈ univ \ J) (hxv : x ≠ v) :
      bareContacts G J x ≤ 2 := by
    have hx3 : bareContacts G J x - 2 = 0 := by
      have hPair := sum_le_sum_of_subset_of_nonneg
        (s := insert v {x}) (t := univ \ J)
        (by
          intro y hy
          simp only [mem_insert, mem_singleton] at hy
          rcases hy with rfl | hy
          · exact hVOut
          · subst y; exact hx)
        (f := fun y => bareContacts G J y - 2)
        (fun _ _ _ => Nat.zero_le _)
      have hne : v ≠ x := Ne.symm hxv
      rw [sum_insert (by simp [hne]), sum_singleton] at hPair
      omega
    omega
  exact ⟨hTCard,hHigh,hNoEx⟩

open Classical in
theorem rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_omitted
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hv8 : bareDegree G v = 8) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 4) (hLow : 5 ≤ bareContacts G (J \ H) v)
    (hpJ : p ∉ J) : False := by
  let S := H.filter (Bare G p)
  let W := H \ insert p S
  let T := J ∩ H
  let R := T ∩ S
  let U := T ∩ W
  let O := W \ J
  have hProfile := rank_eleven_unique_three_spoke_hub_residual c hH hAlpha hpH hp11 hp3 hUnique
  obtain ⟨hTCard,hTGrade,hNoEx⟩ :=
    rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_omitted_profile
      c hH hAlpha hpH hp11 hp3 hUnique hvH hv8 hvp hJ hJ10 hWidth hLow hpJ
  have hS8 : S.card = 8 := by
    obtain ⟨hh,hcard⟩ := bare_row_cut (G := G) (H := H) p
    have hrow : (ManyHigh.bareRow G p ∩ H).card = S.card := by
      rw [hcard]
      rfl
    rw [hrow] at hh
    omega
  have hpS : p ∉ S := by
    intro hpS
    exact (mem_filter.mp hpS).2.1.ne rfl
  have hW4 : W.card = 4 := by
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    change (H \ insert p S).card = 4
    rw [card_sdiff_of_subset hPart, card_insert_of_notMem hpS, hS8, hH]
  have hTPart : T = R ∪ U := by
    ext x
    constructor
    · intro hx
      have hxJ := (mem_inter.mp hx).1
      have hxH := (mem_inter.mp hx).2
      by_cases hxS : x ∈ S
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hx,hxS⟩))
      · have hxp : x ≠ p := by intro he; subst x; exact hpJ hxJ
        have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH, by
          intro h
          rcases mem_insert.mp h with he | hs
          · exact hxp he
          · exact hxS hs⟩
        exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hx,hxW⟩))
    · intro hx
      rcases mem_union.mp hx with hxR | hxU
      · exact (mem_inter.mp hxR).1
      · have hxTW := (mem_inter.mp hxU).1
        have hxJ := (mem_inter.mp hxTW).1
        have hxH := (mem_sdiff.mp (mem_inter.mp hxU).2).1
        exact mem_inter.mpr ⟨hxJ,hxH⟩
  have hDisj : Disjoint R U := by
    apply Finset.disjoint_left.mpr
    intro x hxR hxU
    exact (mem_sdiff.mp (mem_inter.mp hxU).2).2 (mem_insert_of_mem (mem_inter.mp hxR).2)
  have hPartCard : R.card + U.card = 4 := by
    calc
      _ = (R ∪ U).card := (card_union_of_disjoint hDisj).symm
      _ = T.card := by rw [← hTPart]
      _ = 4 := hTCard
  have hRle : R.card ≤ 2 := by
    have hPout : p ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hpJ⟩
    have hpv : p ≠ v := by intro he; subst v; omega
    have hpCap := hNoEx p hPout hpv
    have hSub : R ⊆ J.filter (Bare G p) := by
      intro x hx
      have hxR := mem_inter.mp hx
      have hxT := (mem_inter.mp hxR.1).1
      have hxS := hxR.2
      exact mem_filter.mpr ⟨hxT, (mem_filter.mp hxS).2⟩
    have hh := card_le_card hSub
    change R.card ≤ bareContacts G J p at hh
    omega
  have hOcard : O.card = R.card := by
    have hWJ : W ∩ J = U := by
      ext x
      constructor
      · intro hx
        have hxW := (mem_inter.mp hx).1
        have hxJ := (mem_inter.mp hx).2
        have hxH := (mem_sdiff.mp hxW).1
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨hxJ,hxH⟩,hxW⟩
      · intro hx
        have hxT := (mem_inter.mp hx).1
        have hxJ := (mem_inter.mp hxT).1
        have hxH := (mem_inter.mp hxT).2
        have hxW := (mem_inter.mp hx).2
        exact mem_inter.mpr ⟨hxW,hxJ⟩
    have hWsplit := card_sdiff_add_card_inter W J
    rw [hWJ] at hWsplit
    change O.card + U.card = W.card at hWsplit
    omega
  have hRContacts : ∀ x ∈ R, bareContacts G O x = 2 := by
    intro x hxR
    have hxT := (mem_inter.mp hxR).1
    have hxS := (mem_inter.mp hxR).2
    have hxH := (mem_inter.mp hxT).2
    have hx9 := hTGrade x hxT
    have hxType := hProfile.2.2.1 x hxS
    have hx6 : spokes G H x = 6 := by rcases hxType with h | h <;> omega
    let N := H.filter (Bare G x)
    have hxpBare := (mem_filter.mp hxS).2
    have hxp : Bare G x p := ⟨hxpBare.1.symm, fun ⟨z,hzx,hzp⟩ => hxpBare.2 ⟨z,hzp,hzx⟩⟩
    have hN : N = insert p (W.filter (Bare G x)) := by
      ext y
      constructor
      · intro hy
        have hyH := (mem_filter.mp hy).1
        have hyx := (mem_filter.mp hy).2
        by_cases hyp : y = p
        · subst y
          exact mem_insert_self _ _
        · by_cases hyS : y ∈ S
          · have hpy := (mem_filter.mp hyS).2
            exact False.elim (hpy.2 ⟨x,hxpBare.1.symm,hyx.1⟩)
          · have hyW : y ∈ W := mem_sdiff.mpr ⟨hyH, by
              intro hyIns
              rcases mem_insert.mp hyIns with he | hs
              · exact hyp he
              · exact hyS hs⟩
            exact mem_insert_of_mem (mem_filter.mpr ⟨hyW,hyx⟩)
      · intro hy
        simp only [mem_insert, mem_filter] at hy
        rcases hy with he | ⟨hyW,hyx⟩
        · subst y
          exact mem_filter.mpr ⟨hpH,hxp⟩
        · exact mem_filter.mpr ⟨(mem_sdiff.mp hyW).1,hyx⟩
    have hpW : p ∉ W := by simp [W]
    have hNCard : N.card = 1 + bareContacts G W x := by
      change N.card = 1 + (W.filter (Bare G x)).card
      rw [hN, card_insert_of_notMem (by simp [hpW])]
      omega
    have hWContactEq : bareContacts G W x = bareContacts G O x := by
      unfold bareContacts
      congr 1
      ext y
      constructor
      · intro hy
        obtain ⟨hyW,hyx⟩ := mem_filter.mp hy
        refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyW,?_⟩,hyx⟩
        intro hyJ
        exact hJ (mem_inter.mp hxT).1 hyJ hyx.1.ne hyx.1
      · intro hy
        obtain ⟨hyO,hyx⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨(mem_sdiff.mp hyO).1,hyx⟩
    have hRowEq : (ManyHigh.bareRow G x ∩ H).card = N.card := by
      have hh := (bare_row_cut (G := G) (H := H) x).2
      rw [hh]
      rfl
    have hRow := (bare_row_cut (G := G) (H := H) x).1
    rw [hRowEq] at hRow
    calc
      bareContacts G O x = bareContacts G W x := hWContactEq.symm
      _ = 2 := by
        have hEq : bareContacts G W x = 2 := by
          rw [hNCard] at hRow
          omega
        exact hEq
  have hZero := Erdos151.Order67.rank_eleven_no_eight_spokes c hH hAlpha
  have hSp (x : Fin 67) (hx : x ∈ H) : spokes G H x ≤ 7 := by
    have hc := c.spokesCap x hx
    by_contra! hn
    have hp : 0 < (isolates G H).card := card_pos.mpr ⟨x,mem_filter.mpr ⟨hx,by omega⟩⟩
    omega
  have hUContacts : ∀ x ∈ U, 1 ≤ bareContacts G O x := by
    intro x hxU
    have hxT := (mem_inter.mp hxU).1
    have hxW := (mem_inter.mp hxU).2
    have hxH := (mem_sdiff.mp hxW).1
    have hx9 := hTGrade x hxT
    have hxSp : spokes G H x ≤ 6 := by
      have hNoA := hProfile.2.1 x hxH hx9
      have hc := hSp x hxH
      omega
    have hRow := (bare_row_cut (G := G) (H := H) x).1
    have hHighContacts : 3 ≤ bareContacts G H x := by
      have hRow' : (H.filter (Bare G x)).card + spokes G H x = bareDegree G x := by
        have hEq : ManyHigh.bareRow G x ∩ H = H.filter (Bare G x) := by
          ext y
          simp [ManyHigh.bareRow, and_comm]
        rw [hEq] at hRow
        exact hRow
      change 3 ≤ (H.filter (Bare G x)).card
      omega
    have hCols := hProfile.2.2.2.2.2 x hxW
    have hPart := bareContacts_partition (G := G) (I := H) (H := S) x
    have hHS : H ∩ S = S := inter_eq_right.mpr (filter_subset _ _)
    rw [hHS] at hPart
    rw [hCols] at hPart
    have hOutPos : 0 < bareContacts G (H \ S) x := by omega
    obtain ⟨y,hy⟩ := card_pos.mp (by change 0 < bareContacts G (H \ S) x; exact hOutPos)
    have hyFilter : y ∈ (H \ S).filter (Bare G x) := hy
    have hyHS := (mem_filter.mp hyFilter).1
    have hyx := (mem_filter.mp hyFilter).2
    have hyP : y ≠ p := by
      intro he
      subst y
      have hpx : Bare G p x := ⟨hyx.1.symm,fun ⟨z,hzp,hzx⟩ => hyx.2 ⟨z,hzx,hzp⟩⟩
      exact (mem_sdiff.mp hxW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hxH,hpx⟩))
    have hyW : y ∈ W := mem_sdiff.mpr ⟨(mem_sdiff.mp hyHS).1, by
      intro hyIns
      rcases mem_insert.mp hyIns with he | hyS
      · exact hyP he
      · exact (mem_sdiff.mp hyHS).2 hyS⟩
    have hyNotJ : y ∉ J := by
      intro hyJ
      exact hJ (mem_inter.mp hxT).1 hyJ hyx.1.ne hyx.1
    have hyO : y ∈ O := mem_sdiff.mpr ⟨hyW,hyNotJ⟩
    have hSub : {y} ⊆ O.filter (Bare G x) := by
      intro z hz
      have rflz : z = y := mem_singleton.mp hz
      subst z
      exact mem_filter.mpr ⟨hyO,hyx⟩
    have hh := card_le_card hSub
    change 1 ≤ bareContacts G O x at hh
    exact hh
  have hUpper : ∀ y ∈ O, bareContacts G T y ≤ 2 := by
    intro y hyO
    have hyOut : y ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hyO).2⟩
    have hyv : y ≠ v := by
      intro he
      subst y
      have hvW : v ∈ W := (mem_sdiff.mp hyO).1
      have hvS : v ∈ S := mem_filter.mpr ⟨hvH,hvp⟩
      exact (mem_sdiff.mp hvW).2 (mem_insert_of_mem hvS)
    have hh := hNoEx y hyOut hyv
    exact Nat.le_trans (card_le_card (filter_subset_filter (Bare G y) (inter_subset_left : T ⊆ J))) hh
  exact rank_eleven_unique_three_spoke_hub_crossing_impossible
    hTCard hTPart hDisj hRle hOcard hRContacts hUContacts hUpper

open Classical in
theorem rank_eleven_unique_three_spoke_hub_no_leaf_ten
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p v : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (hvH : v ∈ H) (hv8 : bareDegree G v = 8) (hvp : Bare G p v)
    (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hWidth : (J ∩ H).card ≤ 4) (hLow : 5 ≤ bareContacts G (J \ H) v) : False := by
  by_cases hpJ : p ∈ J
  · exact rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_selected
      c hH hAlpha hpH hp11 hp3 hUnique hvH hv8 hvp hJ hJ10 hWidth hLow hpJ
  · exact rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_omitted
      c hH hAlpha hpH hp11 hp3 hUnique hvH hv8 hvp hJ hJ10 hWidth hLow hpJ

#print axioms rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_omitted_profile
#check rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_omitted
#print axioms rank_eleven_unique_three_spoke_hub_no_leaf_ten_p_omitted
#check rank_eleven_unique_three_spoke_hub_no_leaf_ten
#print axioms rank_eleven_unique_three_spoke_hub_no_leaf_ten
end Erdos151.Order67
