import Order67ThirteenHighTenLowPureFive
import Order67TwelveHighTenInitial
import Order67ManyHighUpperGrades

/-!
# Thirteen highs at independence ten: four-high ten-set budgets and low purity

Let `I` be a maximum ten-set retaining at least six low bare neighbours of an
omitted hub `v`, with at most four selected highs.  The centered bare-sum lower
bound and the grade-deficit cap give `(I ∩ H).card = 4`, total grade deficit at
most `3`, and (using the marked budget at `v`) total spoke deficit at most `11`.

Consequently, if `x,y ∈ I ∩ H` are distinct, at least one is `LowPure`: two
non-`LowPure` highs would each contribute at least six units of
`spoke deficit + 2 * grade deficit`, while the two remaining highs contribute at
least three each and the budgets cap the total at `11 + 2 * 3 = 17 < 18`.
-/

namespace Erdos151.Order67.ThirteenHighTen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)
open Erdos151.Order67.AtMostFiveHigh (fiber fiber_private)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
/-- A maximum ten-set retaining six low bare neighbours of an omitted hub has
exactly four highs and small total grade and spoke deficits. -/
theorem thirteen_ten_four_with_low_retention_budgets
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    {v : Fin 67} (hv : v ∈ H) (hvI : v ∉ I)
    (hLowKeep : 6 ≤ bareContacts G (I \ H) v)
    (hWidth : (I ∩ H).card ≤ 4) :
    (I ∩ H).card = 4 ∧
      (∑ x ∈ I ∩ H, (10 - bareDegree G x)) ≤ 3 ∧
      (∑ x ∈ I ∩ H, (8 - spokes G H x)) ≤ 11 := by
  classical
  let c : Erdos151.Order67.ManyHigh.Context G H :=
    ⟨hG, hNo14, by omega, hLow,
      fun z _ => Erdos151.Order67.ElevenHighThirteen.ten_spokes_le_eight_of_low_grades
        hG hNo14 hAlpha hLow z⟩
  have hFloor : 63 ≤ effective G I :=
    effective_floor_at_local_ten hG hNo14 hI
      (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
  have hMark := c.marked_budget hI (mem_sdiff.mpr ⟨hv, hvI⟩)
  change effective G I + bareContacts G (I \ H) v +
    (∑ x ∈ I ∩ H, (8 - spokes G H x)) + markedShortage G H I v ≤
      5 * I.card + 2 * H.card + (I ∩ H).card at hMark
  have hMarked : 63 + bareContacts G (I \ H) v +
      (∑ x ∈ I ∩ H, (8 - spokes G H x)) ≤ 76 + (I ∩ H).card := by
    omega
  have hKeepI : 6 ≤ bareContacts G I v := by
    have hpart := bareContacts_partition (I := I) (H := H) (G := G) v
    change bareContacts G (I \ H) v + bareContacts G (I ∩ H) v = bareContacts G I v at hpart
    omega
  have hLower : 63 + (6 - 2) ≤ ∑ x ∈ I, bareDegree G x :=
    Erdos151.Order67.ElevenHighThirteen.ten_centered_bare_sum_lower
      hG hNo14 hAlpha hI hI10 hvI hKeepI
  have hCap := Erdos151.Order67.ElevenHighThirteen.ten_bare_sum_add_grade_deficit_cap
    hAlpha hLow I
  have hSum : (∑ x ∈ I, bareDegree G x) =
      (∑ x ∈ I \ H, bareDegree G x) + ∑ x ∈ I ∩ H, bareDegree G x := by
    have hCut := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
    rw [sdiff_inter_self_left] at hCut
    omega
  have hDefSum : (∑ x ∈ I ∩ H, bareDegree G x) +
      (∑ x ∈ I ∩ H, (10 - bareDegree G x)) = 10 * (I ∩ H).card := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _x ∈ I ∩ H, (10 : ℕ) := sum_congr rfl (fun x _ =>
        Nat.add_sub_of_le ((Erdos151.Order67.bare_degree_le_independence_number (G := G) x).trans hAlpha.le))
      _ = _ := by simp [Nat.mul_comm]
  have hLowSum : (∑ x ∈ I \ H, bareDegree G x) ≤ 5 * (I \ H).card := by
    simpa [Nat.mul_comm] using
      sum_le_sum (s := I \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  have hPart := card_sdiff_add_card_inter I H
  refine ⟨by omega, by omega, by omega⟩

#print axioms thirteen_ten_four_with_low_retention_budgets

open Classical in
/-- A non-`LowPure` high pays at least six units of spoke-plus-grade deficit. -/
theorem thirteen_ten_impure_deficit_ge
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    {z : Fin 67} (hzH : z ∈ H) (hz : ¬ LowPure G H z) :
    6 ≤ (8 - spokes G H z) + 2 * (10 - bareDegree G z) := by
  classical
  have hb10 : bareDegree G z ≤ 10 := (thirteen_ten_bare_degree_le_ten hAlpha z)
  have hc8 : spokes G H z ≤ 8 :=
    Erdos151.Order67.ElevenHighThirteen.ten_spokes_le_eight_of_low_grades
      hG hNo14 hAlpha hLow z
  have hNotTen : bareDegree G z ≠ 10 := fun h =>
    hz (ten_low_pure_of_grade_ten (G := G) (H := H) hAlpha h)
  have hNotEightSpoke : spokes G H z ≠ 8 := fun h =>
    hz (ten_low_pure_of_eight_spokes (G := G) (H := H) hG hNo14 hAlpha hLow h)
  by_cases hNine : bareDegree G z = 9
  · by_cases hSix : 6 ≤ spokes G H z
    · exact absurd (ten_low_pure_of_nine_bare_of_six_le_spokes (G := G) (H := H)
        hG hNo14 hAlpha hLow hNine hSix) hz
    · by_cases hFive : spokes G H z = 5
      · exact absurd (ten_low_pure_of_nine_five_spokes_of_eight_spoke (G := G) (H := H)
          hG hNo14 hH hAlpha hLow hu hu8 hzH hNine hFive) hz
      · omega
  · by_cases hEight : bareDegree G z = 8
    · by_cases hSeven : 7 ≤ spokes G H z
      · exact absurd (ten_low_pure_of_eight_bare_of_seven_le_spokes (G := G) (H := H)
          hG hNo14 hAlpha hLow hEight hSeven) hz
      · omega
    · omega

#print axioms thirteen_ten_impure_deficit_ge

open Classical in
/-- In a four-high maximum ten-set retaining six lows, at most one selected high
fails `LowPure`. -/
theorem thirteen_ten_four_one_low_pure
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10)
    {v : Fin 67} (hv : v ∈ H) (hvI : v ∉ I)
    (hLowKeep : 6 ≤ bareContacts G (I \ H) v)
    (hWidth : (I ∩ H).card ≤ 4)
    {x y : Fin 67} (hx : x ∈ I ∩ H) (hy : y ∈ I ∩ H) (hxy : x ≠ y) :
    LowPure G H x ∨ LowPure G H y := by
  classical
  obtain ⟨hS4, hD, hE⟩ := thirteen_ten_four_with_low_retention_budgets
    hG hNo14 hH hAlpha hLow hI hI10 hv hvI hLowKeep hWidth
  let S := I ∩ H
  let D := fun z => 10 - bareDegree G z
  let E := fun z => 8 - spokes G H z
  let R := (S.erase x).erase y
  change S.card = 4 at hS4
  change (∑ z ∈ S, D z) ≤ 3 at hD
  change (∑ z ∈ S, E z) ≤ 11 at hE
  have hxS : x ∈ S := hx
  have hyErase : y ∈ S.erase x := mem_erase.mpr ⟨hxy.symm, hy⟩
  have hR2 : R.card = 2 := by
    change ((S.erase x).erase y).card = 2
    rw [card_erase_of_mem hyErase, card_erase_of_mem hxS, hS4]
  have hSplit (f : Fin 67 → ℕ) :
      (∑ z ∈ R, f z) + f y + f x = ∑ z ∈ S, f z := by
    have h1 := sum_erase_add S f hxS
    have h2 := sum_erase_add (S.erase x) f hyErase
    change (∑ z ∈ R, f z) + f y = ∑ z ∈ S.erase x, f z at h2
    rw [h2, h1]
  have hTrade := sum_le_sum (s := R) (fun z _ =>
    thirteen_ten_spoke_grade_tradeoff hG hNo14 hAlpha hLow z)
  change (∑ _z ∈ R, (3 : ℕ)) ≤ ∑ z ∈ R, (E z + 2 * D z) at hTrade
  simp only [sum_const, smul_eq_mul, hR2] at hTrade
  by_contra hboth
  push Not at hboth
  have hxLower : 6 ≤ E x + 2 * D x := by
    have := thirteen_ten_impure_deficit_ge hG hNo14 hH hAlpha hLow hu hu8
      (mem_inter.mp hx).2 hboth.1
    simpa [D, E] using this
  have hyLower : 6 ≤ E y + 2 * D y := by
    have := thirteen_ten_impure_deficit_ge hG hNo14 hH hAlpha hLow hu hu8
      (mem_inter.mp hy).2 hboth.2
    simpa [D, E] using this
  have hSplitED := hSplit (fun z => E z + 2 * D z)
  have hSumED : (∑ z ∈ S, (E z + 2 * D z)) =
      (∑ z ∈ S, E z) + 2 * ∑ z ∈ S, D z := by
    rw [sum_add_distrib, ← mul_sum]
  omega

#print axioms thirteen_ten_four_one_low_pure

open Classical in
/-- From a nonadjacent pair of high holders private at a low anchor of a maximum
low bare eight-set `C`, construct a maximum ten-set of width four that contains
both holders, omits the hub `u`, and retains six low bare neighbours of `u`. -/
theorem thirteen_ten_pair_successor
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u a x y : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    {C : Finset (Fin 67)} (hC : G.IsIndepSet C) (hC8 : C.card = 8)
    (hCL : C ⊆ lows H) (hOld : ∀ v ∈ C, Bare G u v) (ha : a ∈ C)
    (hx : OrdinaryPrivateAt G C a x) (hy : OrdinaryPrivateAt G C a y)
    (hxH : x ∈ H) (hyH : y ∈ H)
    (hxy : x ≠ y) (hMiss : ¬ G.Adj x y) :
    ∃ I : Finset (Fin 67), G.IsIndepSet I ∧ I.card = 10 ∧ u ∉ I ∧
      (I ∩ H).card = 4 ∧ x ∈ I ∩ H ∧ y ∈ I ∩ H ∧
      6 ≤ bareContacts G (I \ H) u := by
  classical
  let J := insert x (insert y (C.erase a))
  obtain ⟨hJ, hSize⟩ := Erdos151.Order67.AtMostFiveHigh.swap_two hC ha hx hy hxy hMiss
  change G.IsIndepSet J at hJ
  change J.card = C.card + 1 at hSize
  have hJ9 : J.card = 9 := by omega
  have hJSub : J ∩ H ⊆ {x, y} := by
    intro v hv
    obtain ⟨hvJ, hvH⟩ := mem_inter.mp hv
    rcases mem_insert.mp hvJ with rfl | hvJ
    · exact mem_insert_self _ _
    rcases mem_insert.mp hvJ with rfl | hvJ
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hvJ))).2 hvH).elim
  have hJWidth : (J ∩ H).card ≤ 2 := by
    simpa [hxy] using card_le_card hJSub
  have hRetainSub : C.erase a ⊆ (J \ H).filter (Bare G u) := by
    intro v hv
    have hvC := mem_of_mem_erase hv
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hv),
      (mem_sdiff.mp (hCL hvC)).2⟩, hOld v hvC⟩
  have hKeepJ : 7 ≤ bareContacts G (J \ H) u := by
    have hCard : (C.erase a).card ≤ bareContacts G (J \ H) u := card_le_card hRetainSub
    rwa [card_erase_of_mem ha, hC8] at hCard
  have huJ := Erdos151.Order67.TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hNotLocal : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hFloor : 52 ≤ effective G J :=
      effective_floor_at_local_nine hG hNo14 hJ hLoc hJ9
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
    have hCap := Erdos151.Order67.ElevenHighThirteen.ten_bare_sum_cap_of_low_grades
      hAlpha hLow J
    have hCharge := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huJ⟩)
    have hPart := bareContacts_partition (I := J) (H := H) (G := G) u
    omega
  obtain ⟨I, hI, hStep⟩ := exists_ordinary_enlargement_step hJ hNotLocal
  have hI10 : I.card = 10 := by rw [hStep.size, hJ9]
  have hKeep : 6 ≤ bareContacts G (I \ H) u := by
    have hLoss := Erdos151.Order67.TwelveHighUpper.low_contacts_drop_at_most_one
      (H := H) u hStep
    omega
  have hWidth4 : 4 ≤ (I ∩ H).card := by
    by_contra! hSmall
    exact Erdos151.Order67.ElevenHighThirteen.ten_no_width_three_retaining_five_lows
      hG hNo14 hAlpha hLow hI hI10 (by omega) (by omega : 5 ≤ bareContacts G (I \ H) u)
  have hWidthEq : (I ∩ H).card = 4 := by
    have hBound := Erdos151.Order67.AtMostFiveHigh.step_high_bound (H := H) hStep
    omega
  have hChain : EnlargementChain J I 1 := .step hStep.size hStep.lost (.refl I)
  have hCount := enlargement_chain_high_count (H := H) hChain
  have hCap : ((J ∩ H) \ I).card = 0 := by omega
  have hKeepHigh : J ∩ H ⊆ I := sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp hCap)
  have hxI : x ∈ I ∩ H := mem_inter.mpr
    ⟨hKeepHigh (mem_inter.mpr ⟨mem_insert_self _ _, hxH⟩), hxH⟩
  have hyI : y ∈ I ∩ H := mem_inter.mpr
    ⟨hKeepHigh (mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _), hyH⟩), hyH⟩
  have huI : u ∉ I := by
    intro huI
    have hpos : 0 < ((I \ H).filter (Bare G u)).card := by
      change 0 < bareContacts G (I \ H) u
      omega
    obtain ⟨c, hc⟩ := card_pos.mp hpos
    have hcI : c ∈ I := (mem_sdiff.mp (mem_filter.mp hc).1).1
    exact hI huI hcI (mem_filter.mp hc).2.1.ne (mem_filter.mp hc).2.1
  exact ⟨I, hI, hI10, huI, hWidthEq, hxI, hyI, hKeep⟩

#print axioms thirteen_ten_pair_successor

open Classical in
/-- An empty high-holder slot of size three has at most one holder bare to its
anchor: two bare holders together with the third would be an independent triple,
and replacing the anchor by that triple gives a forbidden width-three ten-set. -/
theorem thirteen_ten_empty_slot_bare_card_le_one
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {C : Finset (Fin 67)} (hC : G.IsIndepSet C) (hC8 : C.card = 8)
    (hCL : C ⊆ lows H) (hOld : ∀ v ∈ C, Bare G u v)
    {a : Fin 67} (ha : a ∈ C) (hU3 : (fiber G C (H \ C) a).card = 3) :
    ((fiber G C (H \ C) a).filter (fun z => Bare G z a)).card ≤ 1 := by
  classical
  by_contra! hMany
  obtain ⟨p, hp, q, hq, hpq⟩ := one_lt_card.mp hMany
  have hpU : p ∈ fiber G C (H \ C) a := (mem_filter.mp hp).1
  have hpB : Bare G p a := (mem_filter.mp hp).2
  have hqU : q ∈ fiber G C (H \ C) a := (mem_filter.mp hq).1
  have hqB : Bare G q a := (mem_filter.mp hq).2
  have hpOut : p ∉ C := (mem_sdiff.mp (mem_filter.mp hpU).1).2
  have hqOut : q ∉ C := (mem_sdiff.mp (mem_filter.mp hqU).1).2
  have hqPriv : OrdinaryPrivateAt G C a q := fiber_private hqU hqOut
  have hpPriv : OrdinaryPrivateAt G C a p := fiber_private hpU hpOut
  have hsub2 : ({p, q} : Finset (Fin 67)) ⊆ fiber G C (H \ C) a := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl
    exacts [hpU, hqU]
  have hdiff : ((fiber G C (H \ C) a) \ {p, q}).card = 1 := by
    rw [card_sdiff_of_subset hsub2, hU3]
    simp [hpq]
  obtain ⟨r, hr⟩ := card_pos.mp (by omega : 0 < ((fiber G C (H \ C) a) \ {p, q}).card)
  have hrU : r ∈ fiber G C (H \ C) a := (mem_sdiff.mp hr).1
  have hrNot : r ∉ ({p, q} : Finset (Fin 67)) := (mem_sdiff.mp hr).2
  have hrp : r ≠ p := fun h => hrNot (by simp [h])
  have hrq : r ≠ q := fun h => hrNot (by simp [h])
  have hrOut : r ∉ C := (mem_sdiff.mp (mem_filter.mp hrU).1).2
  have hrPriv : OrdinaryPrivateAt G C a r := fiber_private hrU hrOut
  have hpqNA : ¬ G.Adj p q := fun h => hpB.2 ⟨q, h.symm, hqPriv.2.1⟩
  have hprNA : ¬ G.Adj p r := fun h => hpB.2 ⟨r, h.symm, hrPriv.2.1⟩
  have hqrNA : ¬ G.Adj q r := fun h => hqB.2 ⟨r, h.symm, hrPriv.2.1⟩
  let T : Finset (Fin 67) := {p, q, r}
  have hpNot : p ∉ insert q ({r} : Finset (Fin 67)) := by
    simp only [mem_insert, mem_singleton]
    rintro (h | h)
    · exact hpq h
    · exact hrp h.symm
  have hqNot : q ∉ ({r} : Finset (Fin 67)) := by
    simp only [mem_singleton]
    exact fun h => hrq h.symm
  have hTcard : T.card = 3 := by
    change (insert p (insert q ({r} : Finset (Fin 67)))).card = 3
    rw [card_insert_of_notMem hpNot, card_insert_of_notMem hqNot, card_singleton]
  have hmemT (z : Fin 67) (hz : z ∈ T) : z = p ∨ z = q ∨ z = r := by
    have hz' : z ∈ insert p (insert q ({r} : Finset (Fin 67))) := by simpa [T] using hz
    rcases mem_insert.mp hz' with rfl | hz'
    · exact Or.inl rfl
    rcases mem_insert.mp hz' with rfl | hz'
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (mem_singleton.mp hz'))
  have hTind : G.IsIndepSet T := by
    intro x hx y hy hxy hAdj
    rcases hmemT x hx with rfl | rfl | rfl <;>
      rcases hmemT y hy with rfl | rfl | rfl <;>
      first
      | exact hxy rfl
      | exact hpqNA hAdj
      | exact hpqNA hAdj.symm
      | exact hprNA hAdj
      | exact hprNA hAdj.symm
      | exact hqrNA hAdj
      | exact hqrNA hAdj.symm
  have hUsubH : fiber G C (H \ C) a ⊆ H := fun z hz => (mem_sdiff.mp (mem_filter.mp hz).1).1
  have hTsubU : T ⊆ fiber G C (H \ C) a := by
    intro z hz
    rcases hmemT z hz with rfl | rfl | rfl
    exacts [hpU, hqU, hrU]
  have hPrivT (z : Fin 67) (hz : z ∈ T) : OrdinaryPrivateAt G C a z := by
    rcases hmemT z hz with rfl | rfl | rfl
    · exact hpPriv
    · exact hqPriv
    · exact hrPriv
  let I := C.erase a ∪ T
  have hDisj : Disjoint (C.erase a) T := by
    apply Finset.disjoint_left.mpr
    intro z hz hzT
    exact (hPrivT z hzT).1 (mem_of_mem_erase hz)
  have hIind : G.IsIndepSet I := by
    intro x hx y hy hxy hAdj
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hC (mem_of_mem_erase hx) (mem_of_mem_erase hy) hxy hAdj
    · exact (hPrivT y hy).2.2 x (mem_of_mem_erase hx) (ne_of_mem_erase hx) hAdj.symm
    · exact (hPrivT x hx).2.2 y (mem_of_mem_erase hy) (ne_of_mem_erase hy) hAdj
    · exact hTind hx hy hxy hAdj
  have hI10 : I.card = 10 := by
    change (C.erase a ∪ T).card = 10
    rw [card_union_of_disjoint hDisj, card_erase_of_mem ha, hC8, hTcard]
  have hISub : I ∩ H ⊆ T := by
    intro z hz
    obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
    rcases mem_union.mp hzI with hzC | hzT
    · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hzC))).2 hzH).elim
    · exact hzT
  have hWidth : (I ∩ H).card ≤ 3 := by
    have := card_le_card hISub
    rw [hTcard] at this
    exact this
  have hKeepSub : C.erase a ⊆ (I \ H).filter (Bare G u) := by
    intro z hz
    have hzC := mem_of_mem_erase hz
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ hz,
      (mem_sdiff.mp (hCL hzC)).2⟩, hOld z hzC⟩
  have hKeep : 5 ≤ bareContacts G (I \ H) u := by
    have h := card_le_card hKeepSub
    rw [card_erase_of_mem ha, hC8] at h
    change 5 ≤ ((I \ H).filter (Bare G u)).card
    omega
  exact Erdos151.Order67.ElevenHighThirteen.ten_no_width_three_retaining_five_lows
    hG hNo14 hAlpha hLow hIind hI10 hWidth hKeep

#print axioms thirteen_ten_empty_slot_bare_card_le_one

open Classical in
/-- In an empty slot of size three there is a holder bare to the anchor: if all
three holders are non-bare, either a nonadjacent pair gives two impure highs in a
successor ten-set, or the three form a triangle, creating a `K_4` with the
anchor. -/
theorem thirteen_ten_empty_slot_has_bare
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    {C : Finset (Fin 67)} (hC : G.IsIndepSet C) (hC8 : C.card = 8)
    (hCL : C ⊆ lows H) (hOld : ∀ v ∈ C, Bare G u v)
    {a : Fin 67} (ha : a ∈ C) (hU3 : (fiber G C (H \ C) a).card = 3) :
    ∃ p ∈ fiber G C (H \ C) a, Bare G p a := by
  classical
  by_contra hNo
  push Not at hNo
  by_cases hClique : ∀ x ∈ fiber G C (H \ C) a,
      ∀ y ∈ fiber G C (H \ C) a, x ≠ y → G.Adj x y
  · obtain ⟨x, y, z, hxy, hxz, hyz, hUeq⟩ :=
      Finset.card_eq_three.mp hU3
    have hxU : x ∈ fiber G C (H \ C) a := by rw [hUeq]; simp
    have hyU : y ∈ fiber G C (H \ C) a := by rw [hUeq]; simp
    have hzU : z ∈ fiber G C (H \ C) a := by rw [hUeq]; simp
    have hxPriv : OrdinaryPrivateAt G C a x :=
      fiber_private hxU (mem_sdiff.mp (mem_filter.mp hxU).1).2
    have hyPriv : OrdinaryPrivateAt G C a y :=
      fiber_private hyU (mem_sdiff.mp (mem_filter.mp hyU).1).2
    have hzPriv : OrdinaryPrivateAt G C a z :=
      fiber_private hzU (mem_sdiff.mp (mem_filter.mp hzU).1).2
    exact Erdos151.Order67.AtMostFiveHigh.four_clique_absurd hG
      (hClique x hxU y hyU hxy) (hClique x hxU z hzU hxz)
      (hClique y hyU z hzU hyz)
      hxPriv.2.1.symm hyPriv.2.1.symm hzPriv.2.1.symm
  · push Not at hClique
    obtain ⟨x, hxU, y, hyU, hxy, hNA⟩ := hClique
    have hxOut : x ∉ C := (mem_sdiff.mp (mem_filter.mp hxU).1).2
    have hyOut : y ∉ C := (mem_sdiff.mp (mem_filter.mp hyU).1).2
    have hxH : x ∈ H := (mem_sdiff.mp (mem_filter.mp hxU).1).1
    have hyH : y ∈ H := (mem_sdiff.mp (mem_filter.mp hyU).1).1
    have hxPriv : OrdinaryPrivateAt G C a x := fiber_private hxU hxOut
    have hyPriv : OrdinaryPrivateAt G C a y := fiber_private hyU hyOut
    obtain ⟨I, hI, hI10, huI, hWidth, hxI, hyI, hKeep⟩ :=
      thirteen_ten_pair_successor hG hNo14 hH hAlpha hLow hu hu8 hC hC8 hCL hOld ha
        hxPriv hyPriv hxH hyH hxy hNA
    have hLP := thirteen_ten_four_one_low_pure hG hNo14 hH hAlpha hLow hu hu8
      hI hI10 hu huI hKeep (by omega) hxI hyI hxy
    rcases hLP with hPure | hPure
    · exact (hNo x hxU) (hPure a (mem_sdiff.mp (hCL ha)).2 hxPriv.2.1)
    · exact (hNo y hyU) (hPure a (mem_sdiff.mp (hCL ha)).2 hyPriv.2.1)

#print axioms thirteen_ten_empty_slot_has_bare

open Classical in
/-- In the tight fiber profile, each anchor is either full (two low privates, no
high privates) or empty (three high privates, no low privates). -/
theorem thirteen_ten_fiber_equality_profile
    {C : Finset (Fin 67)} (hC : G.IsIndepSet C) (hC8 : C.card = 8)
    (hCL : C ⊆ lows H)
    (hL2 : ∀ a ∈ C, (fiber G C (lows H \ C) a).card ≤ 2)
    (hU3 : ∀ a ∈ C, (fiber G C (H \ C) a).card ≤ 3)
    (hWeight : ∀ a ∈ C, 3 * (fiber G C (univ \ C) a).card ≤
      6 + (fiber G C (H \ C) a).card)
    (hSumF : (∑ a ∈ C, (fiber G C (univ \ C) a).card) = 20)
    (hSumU : (∑ a ∈ C, (fiber G C (H \ C) a).card) = 12) :
    ∀ a ∈ C,
      ((fiber G C (lows H \ C) a).card = 2 ∧
        (fiber G C (H \ C) a).card = 0) ∨
      ((fiber G C (lows H \ C) a).card = 0 ∧
        (fiber G C (H \ C) a).card = 3) := by
  classical
  have hPart (a : Fin 67) :
      (fiber G C (univ \ C) a).card =
        (fiber G C (lows H \ C) a).card + (fiber G C (H \ C) a).card := by
    have hEq : fiber G C (univ \ C) a =
        fiber G C (lows H \ C) a ∪ fiber G C (H \ C) a := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxW, hcontact⟩ := mem_filter.mp hx
        have hxNotC : x ∉ C := (mem_sdiff.mp hxW).2
        by_cases hxH : x ∈ H
        · exact mem_union_right _ (by
            change x ∈ (H \ C).filter (fun y => C.filter (G.Adj y) = {a})
            exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hxH, hxNotC⟩, hcontact⟩)
        · exact mem_union_left _ (by
            change x ∈ (lows H \ C).filter (fun y => C.filter (G.Adj y) = {a})
            exact mem_filter.mpr
              ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ x, hxH⟩, hxNotC⟩, hcontact⟩)
      · intro hx
        rcases mem_union.mp hx with hx | hx
        · obtain ⟨hxW, hcontact⟩ := mem_filter.mp hx
          change x ∈ (univ \ C).filter (fun y => C.filter (G.Adj y) = {a})
          exact mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hxW).2⟩, hcontact⟩
        · obtain ⟨hxW, hcontact⟩ := mem_filter.mp hx
          change x ∈ (univ \ C).filter (fun y => C.filter (G.Adj y) = {a})
          exact mem_filter.mpr
            ⟨mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hxW).2⟩, hcontact⟩
    have hDisj : Disjoint (fiber G C (lows H \ C) a) (fiber G C (H \ C) a) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      have hxL : x ∉ H :=
        (mem_sdiff.mp (mem_sdiff.mp (mem_filter.mp hx).1).1).2
      have hxH : x ∈ H := (mem_sdiff.mp (mem_filter.mp hy).1).1
      exact hxL hxH
    rw [hEq, card_union_of_disjoint hDisj]
  have hnonneg (a : Fin 67) (ha : a ∈ C) :
      0 ≤ 6 + (fiber G C (H \ C) a).card -
        3 * (fiber G C (univ \ C) a).card := by
    have := hWeight a ha
    omega
  have hsumAdd : (∑ a ∈ C, (6 + (fiber G C (H \ C) a).card -
      3 * (fiber G C (univ \ C) a).card)) +
      (∑ a ∈ C, (3 * (fiber G C (univ \ C) a).card)) =
      ∑ a ∈ C, (6 + (fiber G C (H \ C) a).card) := by
    rw [← Finset.sum_add_distrib]
    apply sum_congr rfl
    intro a ha
    exact Nat.sub_add_cancel (hWeight a ha)
  have hf : (∑ a ∈ C, (6 + (fiber G C (H \ C) a).card)) = 60 := by
    rw [Finset.sum_add_distrib, sum_const, smul_eq_mul, hC8, hSumU]
  have hg : (∑ a ∈ C, (3 * (fiber G C (univ \ C) a).card)) = 60 := by
    rw [← mul_sum, hSumF]
    norm_num
  have hzero : (∑ a ∈ C, (6 + (fiber G C (H \ C) a).card -
      3 * (fiber G C (univ \ C) a).card)) = 0 := by
    omega
  have hall := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hzero
  intro a ha
  have htight := hall a ha
  have hge : 6 + (fiber G C (H \ C) a).card ≤
      3 * (fiber G C (univ \ C) a).card := Nat.le_of_sub_eq_zero htight
  set L := (fiber G C (lows H \ C) a).card with hL
  set U := (fiber G C (H \ C) a).card with hU
  have hpart := hPart a
  rw [← hL, ← hU] at hpart
  have hw := hWeight a ha
  rw [← hU] at hw
  have hLle : L ≤ 2 := by simpa [hL] using hL2 a ha
  have hUle : U ≤ 3 := by simpa [hU] using hU3 a ha
  have hEq3 : 3 * L + 2 * U = 6 := by omega
  have hLcases : L = 0 ∨ L = 1 ∨ L = 2 := by omega
  rcases hLcases with hL0 | hL1 | hL2'
  · have hU3' : U = 3 := by omega
    exact Or.inr ⟨hL0, hU3'⟩
  · omega
  · have hU0 : U = 0 := by omega
    exact Or.inl ⟨hL2', hU0⟩

#print axioms thirteen_ten_fiber_equality_profile

open Classical in
/-- The tight equality profile is impossible: an empty slot supplies a bare holder
and a non-bare holder; swapping the anchor for that pair and enlarging produces a
second empty slot whose two high entrants include a non-bare holder, giving two
non-`LowPure` highs in one four-high ten-set. -/
theorem thirteen_ten_equality_contradiction
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hAlpha : G.indepNum = 10)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    {u : Fin 67} (hu : u ∈ H) (hu8 : spokes G H u = 8)
    {C : Finset (Fin 67)} (hC : G.IsIndepSet C) (hC8 : C.card = 8)
    (hCL : C ⊆ lows H) (hOld : ∀ v ∈ C, Bare G u v)
    (hAllSole : ∀ z ∈ H, z ≠ u → (C.filter (G.Adj z)).card = 1)
    (hProfile : ∀ a ∈ C,
      ((fiber G C (lows H \ C) a).card = 2 ∧ (fiber G C (H \ C) a).card = 0) ∨
      ((fiber G C (lows H \ C) a).card = 0 ∧ (fiber G C (H \ C) a).card = 3))
    (hSumU : (∑ a ∈ C, (fiber G C (H \ C) a).card) = 12) :
    False := by
  classical
  have hExistsSlot : ∃ a ∈ C, (fiber G C (H \ C) a).card = 3 := by
    by_contra! hnone
    have hzero : (∑ a ∈ C, (fiber G C (H \ C) a).card) = 0 := by
      apply Finset.sum_eq_zero
      intro a ha
      rcases hProfile a ha with ⟨_, h0⟩ | ⟨_, h3⟩
      · exact h0
      · exact absurd h3 (hnone a ha)
    omega
  obtain ⟨a, ha, hU3a⟩ := hExistsSlot
  have hBareLe := thirteen_ten_empty_slot_bare_card_le_one hG hNo14 hAlpha hLow
    hC hC8 hCL hOld ha hU3a
  have hBareEx := thirteen_ten_empty_slot_has_bare hG hNo14 hH hAlpha hLow hu hu8
    hC hC8 hCL hOld ha hU3a
  obtain ⟨p, hpU, hpBare⟩ := hBareEx
  have hNonbare2 : 2 ≤ ((fiber G C (H \ C) a).filter (fun z => ¬ Bare G z a)).card := by
    have hpart := card_filter_add_card_filter_not (s := fiber G C (H \ C) a)
      (p := fun z => Bare G z a)
    have hsum : (fiber G C (H \ C) a).card =
        ((fiber G C (H \ C) a).filter (fun z => Bare G z a)).card +
          ((fiber G C (H \ C) a).filter (fun z => ¬ Bare G z a)).card := by
      rw [← hpart]
    omega
  obtain ⟨x, hx⟩ := card_pos.mp (by omega : 0 <
    ((fiber G C (H \ C) a).filter (fun z => ¬ Bare G z a)).card)
  obtain ⟨hxU, hxNonBare⟩ := mem_filter.mp hx
  have hxp : x ≠ p := by
    intro h; subst h; exact hxNonBare hpBare
  have hpOut : p ∉ C := (mem_sdiff.mp (mem_filter.mp hpU).1).2
  have hxOut : x ∉ C := (mem_sdiff.mp (mem_filter.mp hxU).1).2
  have hpPriv : OrdinaryPrivateAt G C a p := fiber_private hpU hpOut
  have hxPriv : OrdinaryPrivateAt G C a x := fiber_private hxU hxOut
  have hpxNA : ¬ G.Adj p x := fun h => hpBare.2 ⟨x, h.symm, hxPriv.2.1⟩
  have hxNotPure : ¬ LowPure G H x := fun hPure =>
    hxNonBare (hPure a (mem_sdiff.mp (hCL ha)).2 hxPriv.2.1)
  let J := insert p (insert x (C.erase a))
  obtain ⟨hJ, hSize⟩ := Erdos151.Order67.AtMostFiveHigh.swap_two hC ha hpPriv hxPriv
    hxp.symm hpxNA
  change G.IsIndepSet J at hJ
  change J.card = C.card + 1 at hSize
  have hJ9 : J.card = 9 := by omega
  have hJsub : J ∩ H ⊆ {p, x} := by
    intro z hz
    obtain ⟨hzJ, hzH⟩ := mem_inter.mp hz
    rcases mem_insert.mp hzJ with rfl | hzJ
    · exact mem_insert_self _ _
    rcases mem_insert.mp hzJ with rfl | hzJ
    · exact mem_insert_of_mem (mem_singleton_self _)
    · exact ((mem_sdiff.mp (hCL (mem_of_mem_erase hzJ))).2 hzH).elim
  have hJwidth : (J ∩ H).card ≤ 2 := by
    have hcard := card_le_card hJsub
    rw [card_insert_of_notMem (by simpa using hxp.symm), card_singleton] at hcard
    exact hcard
  have hRetain : C.erase a ⊆ (J \ H).filter (Bare G u) := by
    intro z hz
    have hzC := mem_of_mem_erase hz
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hz),
      (mem_sdiff.mp (hCL hzC)).2⟩, hOld z hzC⟩
  have hKeepJ : 7 ≤ bareContacts G (J \ H) u := by
    have h := card_le_card hRetain
    rwa [card_erase_of_mem ha, hC8] at h
  have huJ := Erdos151.Order67.TwelveHighUpper.omitted_of_positive_low_contacts hJ
    (by omega : 0 < bareContacts G (J \ H) u)
  have hNotLocal : ¬ OrdinaryLocal G J := by
    intro hLoc
    have hFloor : 52 ≤ effective G J :=
      effective_floor_at_local_nine hG hNo14 hJ hLoc hJ9
    have hRaw := bareDegree_sum_eq_effective_add_excess hJ
    change (∑ v ∈ J, bareDegree G v) = effective G J + _ at hRaw
    have hCap := Erdos151.Order67.ElevenHighThirteen.ten_bare_sum_cap_of_low_grades
      hAlpha hLow J
    have hCharge := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ _, huJ⟩)
    have hPart := bareContacts_partition (I := J) (H := H) (G := G) u
    omega
  have hDom : ∀ z ∉ J, ∃ b ∈ J, G.Adj z b := by
    intro z hzJ
    by_contra! hno
    have hIns : G.IsIndepSet ((insert z J : Finset (Fin 67)) : Set (Fin 67)) :=
      indep_insert_of_misses hJ hno
    have hIns10 : (insert z J).card = 10 := by
      rw [card_insert_of_notMem hzJ, hJ9]
    have hInsWidth : ((insert z J) ∩ H).card ≤ 3 := by
      have hsub : (insert z J) ∩ H ⊆ insert z (J ∩ H) := by
        intro w hw
        obtain ⟨hwI, hwH⟩ := mem_inter.mp hw
        rcases mem_insert.mp hwI with rfl | hwJ
        · exact mem_insert_self _ _
        · exact mem_insert_of_mem (mem_inter.mpr ⟨hwJ, hwH⟩)
      have hcard := card_le_card hsub
      have hle := card_insert_le z (J ∩ H)
      omega
    have hInsKeep : 5 ≤ bareContacts G ((insert z J) \ H) u := by
      have hsub : C.erase a ⊆ ((insert z J) \ H).filter (Bare G u) := by
        intro w hw
        have hwJ : w ∈ J := (mem_sdiff.mp (mem_filter.mp (hRetain hw)).1).1
        exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem hwJ,
          (mem_sdiff.mp (mem_filter.mp (hRetain hw)).1).2⟩,
          (mem_filter.mp (hRetain hw)).2⟩
      have h := card_le_card hsub
      rw [card_erase_of_mem ha, hC8] at h
      change 5 ≤ ((insert z J \ H).filter (Bare G u)).card
      omega
    exact Erdos151.Order67.ElevenHighThirteen.ten_no_width_three_retaining_five_lows
      hG hNo14 hAlpha hLow hIns hIns10 hInsWidth hInsKeep
  have hNotClique : ¬ (∀ b ∈ J, ∀ x1 x2, OrdinaryPrivateAt G J b x1 →
      OrdinaryPrivateAt G J b x2 → x1 ≠ x2 → G.Adj x1 x2) := by
    intro hcl
    exact hNotLocal ⟨hDom, hcl⟩
  push Not at hNotClique
  obtain ⟨b, hbJ, x1, x2, hx1, hx2, hx12, hx12NA⟩ := hNotClique
  let I := insert x1 (insert x2 (J.erase b))
  obtain ⟨hI, hIcard⟩ := Erdos151.Order67.AtMostFiveHigh.swap_two
    hJ hbJ hx1 hx2 hx12 hx12NA
  change G.IsIndepSet I at hI
  change I.card = J.card + 1 at hIcard
  have hI10 : I.card = 10 := by omega
  have hIwidthLe : (I ∩ H).card ≤ 4 := by
    have hsub : I ∩ H ⊆ insert x1 (insert x2 ({p, x} : Finset (Fin 67))) := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzI with rfl | hzI
      · exact mem_insert_self _ _
      rcases mem_insert.mp hzI with rfl | hzI
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem
          (hJsub (mem_inter.mpr ⟨mem_of_mem_erase hzI, hzH⟩)))
    have hcard := card_le_card hsub
    have h2 : ({p, x} : Finset (Fin 67)).card = 2 := by
      rw [card_insert_of_notMem (by simpa using hxp.symm), card_singleton]
    have hle1 := card_insert_le x2 ({p, x} : Finset (Fin 67))
    have hle2 := card_insert_le x1 (insert x2 ({p, x} : Finset (Fin 67)))
    omega
  have hJdiff : J \ I ⊆ {b} := by
    intro z hz
    obtain ⟨hzJ, hzI⟩ := mem_sdiff.mp hz
    rw [mem_singleton]
    by_contra hzb
    apply hzI
    change z ∈ insert x1 (insert x2 (J.erase b))
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hzb, hzJ⟩))
  have hIkeep : 6 ≤ bareContacts G (I \ H) u := by
    have hloss : (C.erase a \ I).card ≤ 1 := by
      have hsub : C.erase a \ I ⊆ J \ I := by
        intro z hz
        exact mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_sdiff.mp hz).1),
          (mem_sdiff.mp hz).2⟩
      exact (card_le_card hsub).trans (by simpa using card_le_card hJdiff)
    have hpart := card_sdiff_add_card_inter (C.erase a) I
    have hinter : (C.erase a ∩ I).card ≤ ((I \ H).filter (Bare G u)).card := by
      apply card_le_card
      intro z hz
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hz).2,
        (mem_sdiff.mp (hCL (mem_of_mem_erase (mem_inter.mp hz).1))).2⟩,
        hOld z (mem_of_mem_erase (mem_inter.mp hz).1)⟩
    rw [card_erase_of_mem ha, hC8] at hpart
    change 6 ≤ ((I \ H).filter (Bare G u)).card
    omega
  have hIwidth4 : 4 ≤ (I ∩ H).card := by
    by_contra! hSmall
    exact Erdos151.Order67.ElevenHighThirteen.ten_no_width_three_retaining_five_lows
      hG hNo14 hAlpha hLow hI hI10 (by omega) (by omega : 5 ≤ bareContacts G (I \ H) u)
  have hIwidth : (I ∩ H).card = 4 := by omega
  have hbHighFalse : b ∉ H := by
    intro hbH
    have hsub : I ∩ H ⊆ insert x1 (insert x2 (({p, x} : Finset (Fin 67)).erase b)) := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzI with rfl | hzI
      · exact mem_insert_self _ _
      rcases mem_insert.mp hzI with rfl | hzI
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · have hzJ : z ∈ J := mem_of_mem_erase hzI
        have hzpx : z ∈ ({p, x} : Finset (Fin 67)) := hJsub (mem_inter.mpr ⟨hzJ, hzH⟩)
        exact mem_insert_of_mem (mem_insert_of_mem
          (mem_erase.mpr ⟨ne_of_mem_erase hzI, hzpx⟩))
    have hbpx : b ∈ ({p, x} : Finset (Fin 67)) := by
      rcases mem_insert.mp hbJ with h | hbJ'
      · exact h ▸ mem_insert_self _ _
      rcases mem_insert.mp hbJ' with h | hbJ''
      · exact h ▸ mem_insert_of_mem (mem_singleton_self _)
      · exact absurd hbH ((mem_sdiff.mp (hCL (mem_of_mem_erase hbJ''))).2)
    have hcard := card_le_card hsub
    have h2 : ({p, x} : Finset (Fin 67)).card = 2 := by
      rw [card_insert_of_notMem (by simpa using hxp.symm), card_singleton]
    have hle2 := card_insert_le x1 (insert x2 (({p, x} : Finset (Fin 67)).erase b))
    have hle1 := card_insert_le x2 (({p, x} : Finset (Fin 67)).erase b)
    have hErase : (({p, x} : Finset (Fin 67)).erase b).card = 1 := by
      rw [card_erase_of_mem hbpx, h2]
    omega
  have hbC : b ∈ C.erase a := by
    rcases mem_insert.mp hbJ with h | hbJ'
    · exact absurd (h ▸ (mem_sdiff.mp (mem_filter.mp hpU).1).1) hbHighFalse
    rcases mem_insert.mp hbJ' with h | hbJ''
    · exact absurd (h ▸ (mem_sdiff.mp (mem_filter.mp hxU).1).1) hbHighFalse
    · exact hbJ''
  have hbLow : b ∉ H := (mem_sdiff.mp (hCL (mem_of_mem_erase hbC))).2
  have hbCmem : b ∈ C := mem_of_mem_erase hbC
  have hx1H : x1 ∈ H := by
    by_contra hNotH
    have hsub : I ∩ H ⊆ insert x2 ({p, x} : Finset (Fin 67)) := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzI with rfl | hzI
      · exact absurd hzH hNotH
      rcases mem_insert.mp hzI with rfl | hzI
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (hJsub (mem_inter.mpr ⟨mem_of_mem_erase hzI, hzH⟩))
    have hcard := card_le_card hsub
    have h2 : ({p, x} : Finset (Fin 67)).card = 2 := by
      rw [card_insert_of_notMem (by simpa using hxp.symm), card_singleton]
    have hle := card_insert_le x2 ({p, x} : Finset (Fin 67))
    omega
  have hx2H : x2 ∈ H := by
    by_contra hNotH
    have hsub : I ∩ H ⊆ insert x1 ({p, x} : Finset (Fin 67)) := by
      intro z hz
      obtain ⟨hzI, hzH⟩ := mem_inter.mp hz
      rcases mem_insert.mp hzI with rfl | hzI
      · exact mem_insert_self _ _
      rcases mem_insert.mp hzI with rfl | hzI
      · exact absurd hzH hNotH
      · exact mem_insert_of_mem (hJsub (mem_inter.mpr ⟨mem_of_mem_erase hzI, hzH⟩))
    have hcard := card_le_card hsub
    have h2 : ({p, x} : Finset (Fin 67)).card = 2 := by
      rw [card_insert_of_notMem (by simpa using hxp.symm), card_singleton]
    have hle := card_insert_le x1 ({p, x} : Finset (Fin 67))
    omega
  have hU (z : Fin 67) (hzH : z ∈ H) (hzb : OrdinaryPrivateAt G J b z) :
      z ∈ fiber G C (H \ C) b := by
    have hzu : z ≠ u := by
      intro hzu
      subst z
      obtain ⟨c, hc⟩ := card_pos.mp (by
        rw [card_erase_of_mem hbC, card_erase_of_mem ha, hC8]
        norm_num : 0 < ((C.erase a).erase b).card)
      have hcC := mem_of_mem_erase (mem_of_mem_erase hc)
      have hcb : c ≠ b := ne_of_mem_erase hc
      have hcJ : c ∈ J := mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase hc))
      exact (hzb.2.2 c hcJ hcb) (hOld c hcC).1
    have hcontact : (C.filter (G.Adj z)).card = 1 := hAllSole z hzH hzu
    obtain ⟨a', ha'⟩ := card_eq_one.mp hcontact
    have hbF : b ∈ C.filter (G.Adj z) := mem_filter.mpr ⟨hbCmem, hzb.2.1⟩
    have hab : a' = b := by
      rw [ha'] at hbF
      exact (mem_singleton.mp hbF).symm
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨hzH, ?_⟩, ?_⟩
    · intro hzC
      exact (mem_sdiff.mp (hCL hzC)).2 hzH
    · rw [ha', hab]
  have hx1U : x1 ∈ fiber G C (H \ C) b := hU x1 hx1H hx1
  have hx2U : x2 ∈ fiber G C (H \ C) b := hU x2 hx2H hx2
  have hUb2 : 2 ≤ (fiber G C (H \ C) b).card := by
    have hsub : ({x1, x2} : Finset (Fin 67)) ⊆ fiber G C (H \ C) b := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      exacts [hx1U, hx2U]
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (by simpa using hx12), card_singleton] at hcard
    omega
  have hUb3 : (fiber G C (H \ C) b).card = 3 := by
    rcases hProfile b hbCmem with ⟨_, h0⟩ | ⟨_, h3⟩
    · omega
    · exact h3
  have hbBareLe := thirteen_ten_empty_slot_bare_card_le_one hG hNo14 hAlpha hLow
    hC hC8 hCL hOld hbCmem hUb3
  have hnotBothBare : ¬ (Bare G x1 b ∧ Bare G x2 b) := by
    intro hboth
    have hsub : ({x1, x2} : Finset (Fin 67)) ⊆
        (fiber G C (H \ C) b).filter (fun z => Bare G z b) := by
      intro z hz
      simp only [mem_insert, mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact mem_filter.mpr ⟨hx1U, hboth.1⟩
      · exact mem_filter.mpr ⟨hx2U, hboth.2⟩
    have hcard := card_le_card hsub
    rw [card_insert_of_notMem (by simpa using hx12), card_singleton] at hcard
    omega
  have hsomeNonBare : ¬ Bare G x1 b ∨ ¬ Bare G x2 b := by
    by_contra h
    push Not at h
    exact hnotBothBare h
  have hxH : x ∈ H := (mem_sdiff.mp (mem_filter.mp hxU).1).1
  have hxJ : x ∈ J := mem_insert_of_mem (mem_insert_self _ _)
  have hxI : x ∈ I := by
    change x ∈ insert x1 (insert x2 (J.erase b))
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_erase.mpr ⟨fun h => hbLow (h ▸ hxH), hxJ⟩))
  have hxIH : x ∈ I ∩ H := mem_inter.mpr ⟨hxI, hxH⟩
  have huI : u ∉ I := by
    intro huI
    obtain ⟨c, hc⟩ := card_pos.mp (by
      rw [card_erase_of_mem hbC, card_erase_of_mem ha, hC8]
      norm_num : 0 < ((C.erase a).erase b).card)
    have hcC := mem_of_mem_erase (mem_of_mem_erase hc)
    have hcJ : c ∈ J := mem_insert_of_mem (mem_insert_of_mem (mem_of_mem_erase hc))
    have hcI : c ∈ I := by
      change c ∈ insert x1 (insert x2 (J.erase b))
      exact mem_insert_of_mem (mem_insert_of_mem
        (mem_erase.mpr ⟨ne_of_mem_erase hc, hcJ⟩))
    exact hI huI hcI (hOld c hcC).1.ne (hOld c hcC).1
  rcases hsomeNonBare with hx1nb | hx2nb
  · have hx1I : x1 ∈ I := by
      change x1 ∈ insert x1 (insert x2 (J.erase b))
      exact mem_insert_self _ _
    have hx1IH : x1 ∈ I ∩ H := mem_inter.mpr ⟨hx1I, hx1H⟩
    have hx1x : x ≠ x1 := fun h => hx1.1 (h ▸ hxJ)
    have hx1NotPure : ¬ LowPure G H x1 := fun hP => hx1nb (hP b hbLow hx1.2.1)
    rcases thirteen_ten_four_one_low_pure hG hNo14 hH hAlpha hLow hu hu8
      hI hI10 hu huI hIkeep hIwidthLe hxIH hx1IH hx1x with h | h
    · exact hxNotPure h
    · exact hx1NotPure h
  · have hx2I : x2 ∈ I := by
      change x2 ∈ insert x1 (insert x2 (J.erase b))
      exact mem_insert_of_mem (mem_insert_self _ _)
    have hx2IH : x2 ∈ I ∩ H := mem_inter.mpr ⟨hx2I, hx2H⟩
    have hx2x : x ≠ x2 := fun h => hx2.1 (h ▸ hxJ)
    have hx2NotPure : ¬ LowPure G H x2 := fun hP => hx2nb (hP b hbLow hx2.2.1)
    rcases thirteen_ten_four_one_low_pure hG hNo14 hH hAlpha hLow hu hu8
      hI hI10 hu huI hIkeep hIwidthLe hxIH hx2IH hx2x with h | h
    · exact hxNotPure h
    · exact hx2NotPure h

#print axioms thirteen_ten_equality_contradiction


end Erdos151.Order67.ThirteenHighTen
