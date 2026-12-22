import Order67ElevenHighElevenIsolation
import Order67AtMostFiveHighCommon
import Order67TenAnchorLinkCaps

/-! Retention bounds and ordinary low degrees with eleven highs at independence ten. -/
namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open AtMostFiveHigh (ordinaryContacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
private theorem Context.ten_retained_floor (c : Context G H)
    (hAlpha : G.indepNum = 10) {I : Finset (Fin 67)}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) : 63 ≤ effective G I :=
  effective_floor_at_local_ten c.fourFree c.no14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10

open Classical in
private theorem Context.raw_with_excess_retained_degree (c : Context G H)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) :
    effective G I + (∑ v ∈ univ \ I, (bareContacts G I v - 2)) ≤
      5 * (I \ H).card + ∑ v ∈ I ∩ H, bareDegree G v := by
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  change (∑ v ∈ I, bareDegree G v) = effective G I + _ at hRaw
  have hSplit := sum_sdiff (f := bareDegree G) (show I ∩ H ⊆ I from inter_subset_left)
  rw [sdiff_inter_self_left I H] at hSplit
  have hLow := c.low_raw_cap (J := I \ H)
    (fun v hv => mem_sdiff.mpr ⟨mem_univ v, (mem_sdiff.mp hv).2⟩)
  omega

open Classical in
theorem Context.ten_maximum_width_ge_four_of_grade_le_nine (c : Context G H)
    (hAlpha : G.indepNum = 10) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    4 ≤ (I ∩ H).card := by
  have hFloor := c.ten_retained_floor hAlpha hI hI10
  have hRaw := c.raw_with_excess_retained_degree hI
  have hSum := sum_le_sum (s := I ∩ H) fun v hv => hGrade v (mem_inter.mp hv).2
  rw [sum_const, smul_eq_mul] at hSum
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
/-- The marked rank-ten bound with explicit spoke deficits and crossing shortages. -/
theorem Context.ten_six_spoke_marked_budget (c : Context G H)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6) {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hu : u ∈ H \ I) :
    effective G I + bareContacts G (I \ H) u + (I ∩ H).card +
      (∑ v ∈ I ∩ H, (6 - spokes G H v)) +
      (∑ w ∈ (H \ I).erase u, (2 - bareContacts G (I ∩ H) w)) ≤ 72 := by
  have hMark := c.marked_spoke_budget hI hu
  have hSpokeSum : (∑ v ∈ I ∩ H, (6 - spokes G H v)) +
      (∑ v ∈ I ∩ H, spokes G H v) = 6 * (I ∩ H).card := by
    rw [← sum_add_distrib]
    have hEach : ∀ v ∈ I ∩ H, (6 - spokes G H v) + spokes G H v = 6 :=
      fun v hv => Nat.sub_add_cancel (hSpokes v (mem_inter.mp hv).2)
    rw [sum_congr rfl hEach, sum_const, smul_eq_mul, Nat.mul_comm]
  have hPart := card_sdiff_add_card_inter I H
  have hHigh := c.high_partition I
  omega

private theorem grade_le_eight_add_deficit (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {v : Fin 67} (hv : v ∈ H) : bareDegree G v ≤ 8 + (6 - spokes G H v) := by
  have hb := hGrade v hv
  have hc := hSpokes v hv
  by_cases hv9 : bareDegree G v = 9
  · have := hNoNineSix v hv hv9
    omega
  · omega

open Classical in
theorem Context.ten_retained_rows (c : Context G H) (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hu : u ∈ H \ I) :
    bareContacts G (I \ H) u ≤ 4 ∧
      (bareContacts G (I \ H) u = 4 →
        (I ∩ H).card = 5 ∧ bareContacts G (I ∩ H) u = 0) := by
  let S := I ∩ H
  let O := (H \ I).erase u
  have hFloor := c.ten_retained_floor hAlpha hI hI10
  have hWidth : 4 ≤ S.card := c.ten_maximum_width_ge_four_of_grade_le_nine hAlpha hGrade hI hI10
  have hMark := c.ten_six_spoke_marked_budget hSpokes hI hI10 hu
  change effective G I + bareContacts G (I \ H) u + S.card +
    (∑ v ∈ S, (6 - spokes G H v)) + (∑ w ∈ O, (2 - bareContacts G S w)) ≤ 72 at hMark
  have hRaw := c.raw_with_excess_retained_degree hI
  change _ ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hRaw
  have hGrades := sum_le_sum (s := S) fun v hv =>
    grade_le_eight_add_deficit hSpokes hGrade hNoNineSix (mem_inter.mp hv).2
  rw [sum_add_distrib, sum_const, smul_eq_mul] at hGrades
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) u
  change bareContacts G (I \ H) u + bareContacts G S u = bareContacts G I u at hSplit
  have hExcess := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩)
  refine ⟨by omega, fun hFour => ?_⟩
  have hFive : S.card = 5 := by omega
  have hDeficit : (∑ v ∈ S, (6 - spokes G H v)) = 0 := by omega
  have hShort : (∑ w ∈ O, (2 - bareContacts G S w)) = 0 := by omega
  have hChosen (v : Fin 67) (hv : v ∈ S) : bareContacts G H v ≤ 2 := by
    have hvH := (mem_inter.mp hv).2
    have hD := single_le_sum (s := S) (f := fun v => 6 - spokes G H v)
      (fun _ _ => Nat.zero_le _) hv
    have hSp := hSpokes v hvH
    have hb := grade_le_eight_add_deficit hSpokes hGrade hNoNineSix hvH
    have hGradeSplit := bare_grade_spoke_split (G := G) (H := H) v
    omega
  have hSupply := sum_le_sum (s := S) hChosen
  rw [sum_const, smul_eq_mul, sum_bareContacts_comm] at hSupply
  have hReceive (w : Fin 67) (hw : w ∈ O) : 2 ≤ bareContacts G S w := by
    have h := single_le_sum (s := O) (f := fun w => 2 - bareContacts G S w)
      (fun _ _ => Nat.zero_le _) hw
    omega
  have hDemand := sum_le_sum (s := O) hReceive
  rw [sum_const, smul_eq_mul] at hDemand
  change O.card * 2 ≤ _ at hDemand
  have hHigh : (H \ I).card + S.card = 11 := c.high_partition I
  have hO : O.card = (H \ I).card - 1 := card_erase_of_mem hu
  have hSubset : O ⊆ H.erase u := by
    intro w hw
    obtain ⟨hne, hw⟩ := mem_erase.mp hw
    exact mem_erase.mpr ⟨hne, (mem_sdiff.mp hw).1⟩
  have hOther := sum_le_sum_of_subset_of_nonneg hSubset
    (f := fun w => bareContacts G S w) (fun _ _ _ => Nat.zero_le _)
  have hAdd := sum_erase_add H (fun w => bareContacts G S w) (mem_sdiff.mp hu).1
  change S.card = 5 ∧ bareContacts G S u = 0
  exact ⟨hFive, by omega⟩

open Classical in
theorem Context.ten_retained_three_width_four_profile (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {I : Finset (Fin 67)} {u : Fin 67}
    (hI : G.IsIndepSet I) (hI10 : I.card = 10) (hu : u ∈ H \ I)
    (hWidth : (I ∩ H).card = 4) (hRetain : 3 ≤ bareContacts G (I \ H) u) :
    ((I ∩ H).filter fun v => bareDegree G v = 9 ∧ spokes G H v = 5).card = 2 ∧
      (∀ v ∈ I ∩ H, bareDegree G v = 9 ∧ spokes G H v = 5 ∨
        bareDegree G v = 8 ∧ spokes G H v = 6) := by
  let S := I ∩ H
  let N := S.filter fun v => bareDegree G v = 9
  let D := ∑ v ∈ S, (6 - spokes G H v)
  change S.card = 4 at hWidth
  have hFloor := c.ten_retained_floor hAlpha hI hI10
  have hMark := c.ten_six_spoke_marked_budget hSpokes hI hI10 hu
  change effective G I + bareContacts G (I \ H) u + S.card + D + _ ≤ 72 at hMark
  have hRaw := c.raw_with_excess_retained_degree hI
  change _ ≤ 5 * (I \ H).card + ∑ v ∈ S, bareDegree G v at hRaw
  have hSplit := bareContacts_partition (G := G) (I := I) (H := H) u
  have hExcess := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, (mem_sdiff.mp hu).2⟩)
  have hPart : (I \ H).card + S.card = I.card := card_sdiff_add_card_inter I H
  let flag (v : Fin 67) : Nat := if bareDegree G v = 9 then 1 else 0
  have hFlags : (∑ v ∈ S, flag v) = N.card := by simp [flag, N]
  have hEachGrade (v : Fin 67) (hv : v ∈ S) : bareDegree G v ≤ 8 + flag v := by
    have hb := hGrade v (mem_inter.mp hv).2
    dsimp [flag]
    split <;> omega
  have hEachDeficit (v : Fin 67) (hv : v ∈ S) : flag v ≤ 6 - spokes G H v := by
    have hc := hSpokes v (mem_inter.mp hv).2
    dsimp [flag]
    split
    · rename_i h9
      have := hNoNineSix v (mem_inter.mp hv).2 h9
      omega
    · omega
  have hBudgetGrade := sum_le_sum (s := S) hEachGrade
  rw [sum_add_distrib, sum_const, smul_eq_mul, hFlags] at hBudgetGrade
  have hBudgetDeficit := sum_le_sum (s := S) hEachDeficit
  rw [hFlags] at hBudgetDeficit
  change N.card ≤ D at hBudgetDeficit
  have hN : N.card = 2 := by omega
  have hGradeEq : ∀ v ∈ S, bareDegree G v = 8 + flag v := by
    apply (sum_eq_sum_iff_of_le hEachGrade).mp
    rw [sum_add_distrib, sum_const, smul_eq_mul, hFlags]
    omega
  have hDeficitEq : ∀ v ∈ S, flag v = 6 - spokes G H v := by
    apply (sum_eq_sum_iff_of_le hEachDeficit).mp
    rw [hFlags]
    change N.card = D
    omega
  have hTypes (v : Fin 67) (hv : v ∈ S) :
      bareDegree G v = 9 ∧ spokes G H v = 5 ∨ bareDegree G v = 8 ∧ spokes G H v = 6 := by
    have hb := hGradeEq v hv
    have hc := hDeficitEq v hv
    have hSp := hSpokes v (mem_inter.mp hv).2
    by_cases h9 : bareDegree G v = 9
    · simp [flag, h9] at hc
      exact Or.inl ⟨h9, by omega⟩
    · simp [flag, h9] at hb hc
      exact Or.inr ⟨hb, by omega⟩
  have hFilter : (S.filter fun v => bareDegree G v = 9 ∧ spokes G H v = 5) = N := by
    ext v
    simp only [N, mem_filter]
    constructor
    · rintro ⟨hv, hb, _⟩
      exact ⟨hv, hb⟩
    · rintro ⟨hv, hb⟩
      rcases hTypes v hv with h | h
      · exact ⟨hv, h⟩
      · omega
  exact ⟨by rw [show I ∩ H = S from rfl, hFilter, hN], hTypes⟩

open Classical in
noncomputable def tenExtraNeighbors (G : SimpleGraph (Fin 67)) (u : Fin 67) :
    Finset (Fin 67) :=
  G.neighborFinset u \ univ.filter (Bare G u)

open Classical in
theorem ten_extra_neighbor_partition (u : Fin 67) :
    bareDegree G u + (tenExtraNeighbors G u).card = G.degree u := by
  let B := univ.filter (Bare G u)
  have hSub : B ⊆ G.neighborFinset u := fun v hv =>
    (G.mem_neighborFinset _ _).mpr (mem_filter.mp hv).2.1
  have hCard := card_sdiff_add_card_eq_card hSub
  change (tenExtraNeighbors G u).card + bareDegree G u = (G.neighborFinset u).card at hCard
  rw [G.card_neighborFinset_eq_degree] at hCard
  omega

open Classical in
theorem ten_extra_low_neighbor_partition (u : Fin 67) :
    spokes G H u + ((tenExtraNeighbors G u) ∩ lows H).card =
      ordinaryContacts G (lows H) u := by
  let C := (lows H).filter (Bare G u)
  let L := (lows H).filter (G.Adj u)
  have hSub : C ⊆ L := fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩
  have hEq : L \ C = tenExtraNeighbors G u ∩ lows H := by
    ext v
    simp only [L, C, tenExtraNeighbors, mem_sdiff, mem_inter, mem_filter, mem_univ, true_and,
      G.mem_neighborFinset]
    constructor
    · rintro ⟨⟨hv, huv⟩, hn⟩
      exact ⟨⟨huv, fun hb => hn ⟨hv, hb⟩⟩, hv⟩
    · rintro ⟨⟨huv, hn⟩, hv⟩
      exact ⟨⟨hv, huv⟩, fun hb => hn hb.2⟩
  have hCard := card_sdiff_add_card_eq_card hSub
  rw [hEq] at hCard
  exact (Nat.add_comm _ _).trans hCard

open Classical in
/-- Extra ordinary neighbors do not meet the bare neighborhood. -/
theorem ten_bare_row_with_extras (u : Fin 67) {X : Finset (Fin 67)}
    (hX : X ⊆ tenExtraNeighbors G u) (hXInd : G.IsIndepSet X) :
    let B := univ.filter (Bare G u)
    let I := B ∪ X
    G.IsIndepSet I ∧ I.card = bareDegree G u + X.card ∧ u ∉ I ∧
      bareContacts G (I \ H) u = spokes G H u ∧
      bareContacts G I u = bareDegree G u ∧
      bareContacts G H u ≤ (I ∩ H).card := by
  let B := univ.filter (Bare G u)
  let I := B ∪ X
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ u
  have hMask (v : Fin 67) (hv : v ∈ X) : ¬ Bare G u v := fun hb =>
    (mem_sdiff.mp (hX hv)).2 (mem_filter.mpr ⟨mem_univ _, hb⟩)
  have hMiss (v : Fin 67) (hv : v ∈ X) (w : Fin 67) (hw : w ∈ B) : ¬ G.Adj v w :=
    fun hvw => (mem_filter.mp hw).2.2
      ⟨v, ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hX hv)).1).symm, hvw⟩
  have hInd : G.IsIndepSet I := by
    intro v hv w hw hne hvw
    rcases mem_union.mp hv with hv | hv <;> rcases mem_union.mp hw with hw | hw
    · exact hB hv hw hne hvw
    · exact hMiss w hw v hv hvw.symm
    · exact hMiss v hv w hw hvw
    · exact hXInd hv hw hne hvw
  have hCard : I.card = bareDegree G u + X.card := by
    have hDisj : Disjoint B X := disjoint_left.mpr fun v hvB hvX =>
      hMask v hvX (mem_filter.mp hvB).2
    exact card_union_of_disjoint hDisj
  have huI : u ∉ I := by
    intro hu
    rcases mem_union.mp hu with huB | huX
    · exact G.irrefl (mem_filter.mp huB).2.1
    · exact G.irrefl ((G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hX huX)).1)
  have hBare : I.filter (Bare G u) = B := by
    ext v
    constructor
    · exact fun hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
    · exact fun hv => mem_filter.mpr ⟨mem_union_left X hv, (mem_filter.mp hv).2⟩
  have hBareLow : (I \ H).filter (Bare G u) = (lows H).filter (Bare G u) := by
    ext v
    constructor
    · intro hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp (mem_filter.mp hv).1).2⟩,
        (mem_filter.mp hv).2⟩
    · intro hv
      obtain ⟨hvL, hvB⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left X (mem_filter.mpr ⟨mem_univ _, hvB⟩),
        (mem_sdiff.mp hvL).2⟩, hvB⟩
  have hHigh : H.filter (Bare G u) ⊆ I ∩ H := fun v hv =>
    mem_inter.mpr ⟨mem_union_left X (mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩),
      (mem_filter.mp hv).1⟩
  exact ⟨hInd, hCard, huI, congrArg card hBareLow, congrArg card hBare, card_le_card hHigh⟩

open Classical in
theorem ten_bare_union_low_extras_width (u : Fin 67) {X : Finset (Fin 67)}
    (hX : X ⊆ lows H) :
    (((univ.filter (Bare G u)) ∪ X) ∩ H).card = bareContacts G H u := by
  rw [union_inter_distrib_right, low_inter_empty hX, union_empty]
  have hEq : univ.filter (Bare G u) ∩ H = H.filter (Bare G u) := by
    ext v
    simp [and_comm]
  exact congrArg card hEq

open Classical in
/-- At grade nine, each ordinary neighbor within the highs is bare. -/
theorem Context.ten_grade_nine_high_edges_bare (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    {u y : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hy : y ∈ H)
    (huy : G.Adj u y) : Bare G u y := by
  by_contra hNot
  have hyExtra : y ∈ tenExtraNeighbors G u :=
    mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr huy, fun h => hNot (mem_filter.mp h).2⟩
  let B := univ.filter (Bare G u)
  let X : Finset (Fin 67) := {y}
  let I := B ∪ X
  have hX : X ⊆ tenExtraNeighbors G u := singleton_subset_iff.mpr hyExtra
  have hXInd : G.IsIndepSet X := by simp [X]
  obtain ⟨hI, hIcard, huI, hQ, _, _⟩ := ten_bare_row_with_extras (H := H) u hX hXInd
  change G.IsIndepSet I at hI
  change I.card = bareDegree G u + X.card at hIcard
  change bareContacts G (I \ H) u = spokes G H u at hQ
  have hI10 : I.card = 10 := by simpa [X, hu9] using hIcard
  have hFloor := c.ten_retained_floor hAlpha hI hI10
  have hMark := c.ten_six_spoke_marked_budget hSpokes hI hI10 (mem_sdiff.mpr ⟨hu, huI⟩)
  have hIeq : I = insert y B := by simp [I, X, union_comm]
  have hBeq : B ∩ H = H.filter (Bare G u) := by ext v; simp [B, and_comm]
  have hyB : y ∉ B := fun h => hNot (mem_filter.mp h).2
  have hJ : (I ∩ H).card = bareContacts G H u + 1 := by
    rw [hIeq, insert_inter_of_mem hy, card_insert_of_notMem (fun h => hyB (mem_inter.mp h).1),
      hBeq]
    rfl
  have hSplit := bare_grade_spoke_split (G := G) (H := H) u
  omega

open Classical in
theorem Context.ten_grade_nine_pure_of_three_spokes (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) (hu3 : 3 ≤ spokes G H u) :
    (∀ y, G.Adj u y → Bare G u y) ∧ G.degree u = 9 := by
  let B := univ.filter (Bare G u)
  have hPure (y : Fin 67) (huy : G.Adj u y) : Bare G u y := by
    by_contra hNot
    have hy : y ∈ tenExtraNeighbors G u :=
      mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr huy, fun hy => hNot (mem_filter.mp hy).2⟩
    let X : Finset (Fin 67) := {y}
    have hX : X ⊆ tenExtraNeighbors G u := singleton_subset_iff.mpr hy
    have hXInd : G.IsIndepSet X := by simp [X]
    obtain ⟨hI, hIcard, huI, hQ, hP, hj⟩ := ten_bare_row_with_extras (H := H) u hX hXInd
    let I := B ∪ X
    change G.IsIndepSet I at hI
    change I.card = bareDegree G u + X.card at hIcard
    change bareContacts G (I \ H) u = spokes G H u at hQ
    change bareContacts G I u = bareDegree G u at hP
    change bareContacts G H u ≤ (I ∩ H).card at hj
    have hI10 : I.card = 10 := by simpa [X, hu9] using hIcard
    have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
    have hFloor := c.ten_retained_floor hAlpha hI hI10
    have hRetained := c.ten_retained_rows hAlpha hSpokes hGrade hNoNineSix hI hI10 huOut
    have hMark := c.ten_six_spoke_marked_budget hSpokes hI hI10 huOut
    have hSplit := bare_grade_spoke_split (G := G) (H := H) u
    have hContactSplit := bareContacts_partition (G := G) (I := I) (H := H) u
    have huCases : spokes G H u = 3 ∨ spokes G H u = 4 := by
      have := hRetained.1
      exact by omega
    rcases huCases with huEq | huEq
    · have hS6 : (I ∩ H).card = 6 := by omega
      have hDeficit : (∑ v ∈ I ∩ H, (6 - spokes G H v)) = 0 := by omega
      have hEach (v : Fin 67) (hv : v ∈ I ∩ H) : bareDegree G v ≤ 8 := by
        have hD := single_le_sum (s := I ∩ H) (f := fun w => 6 - spokes G H w)
          (fun _ _ => Nat.zero_le _) hv
        have hb := grade_le_eight_add_deficit hSpokes hGrade hNoNineSix (mem_inter.mp hv).2
        omega
      have hHigh := sum_le_sum (s := I ∩ H) hEach
      rw [sum_const, smul_eq_mul] at hHigh
      have hRaw := c.raw_with_excess_retained_degree hI
      have hPart := card_sdiff_add_card_inter I H
      have hExtra := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
        (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
      omega
    · have hFour : bareContacts G (I \ H) u = 4 := hQ.trans huEq
      have hNoContact := (hRetained.2 hFour).2
      omega
  refine ⟨hPure, ?_⟩
  have hEq : G.neighborFinset u = B := by
    ext v
    simp only [B, G.mem_neighborFinset, mem_filter, mem_univ, true_and]
    exact ⟨hPure v, And.left⟩
  rw [← G.card_neighborFinset_eq_degree, hEq]
  exact hu9

open Classical in
theorem Context.ten_grade_nine_low_degree_bound (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    (hOrdNine : ∀ v ∈ H, bareDegree G v = 9 → G.degree v ≤ 11)
    {u : Fin 67} (hu : u ∈ H) (hu9 : bareDegree G u = 9) :
    ordinaryContacts G (lows H) u ≤ 5 ∧
      (spokes G H u ≠ 5 → ordinaryContacts G (lows H) u ≤ 4) := by
  have hCap := hSpokes u hu
  have hne := hNoNineSix u hu hu9
  by_cases hu3 : 3 ≤ spokes G H u
  · obtain ⟨hPure, _⟩ := c.ten_grade_nine_pure_of_three_spokes hAlpha hSpokes hGrade
      hNoNineSix hu hu9 hu3
    have hEq : (lows H).filter (G.Adj u) = (lows H).filter (Bare G u) := by
      ext v
      simp only [mem_filter]
      exact ⟨fun ⟨hv, huv⟩ => ⟨hv, hPure v huv⟩, fun ⟨hv, huv⟩ => ⟨hv, huv.1⟩⟩
    have hCard : ordinaryContacts G (lows H) u = spokes G H u := congrArg card hEq
    omega
  · have hDeg := hOrdNine u hu hu9
    have hOrdSplit := ordinary_degree_high_low_partition G H u
    change ordinaryContacts G (lows H) u + ordinaryContacts G H u = G.degree u at hOrdSplit
    have hBareSplit := bare_grade_spoke_split (G := G) (H := H) u
    have hLE : bareContacts G H u ≤ ordinaryContacts G H u :=
      card_le_card (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩)
    omega

open Classical in
theorem Context.ten_extra_neighbors_triangle_free (c : Context G H) {u : Fin 67}
    {X : Finset (Fin 67)} (hX : X ⊆ tenExtraNeighbors G u) :
    G.CliqueFreeOn (X : Set (Fin 67)) 3 := by
  intro T hTX hTri
  exact c.fourFree _ (hTri.insert (a := u) fun v hv =>
    (G.mem_neighborFinset _ _).mp (mem_sdiff.mp (hX (hTX hv))).1)

open Classical in
theorem Context.ten_extra_clique_card_le_two (c : Context G H) {u : Fin 67} {X : Finset (Fin 67)}
    (hX : X ⊆ tenExtraNeighbors G u) (hClique : G.IsClique (X : Set (Fin 67))) :
    X.card ≤ 2 := by
  by_contra! hLarge
  obtain ⟨T, hSub, hT⟩ := exists_subset_card_eq (show 3 ≤ X.card by omega)
  exact c.ten_extra_neighbors_triangle_free (hSub.trans hX) Subset.rfl
    ⟨hClique.subset (coe_subset.mpr hSub), hT⟩

open Classical in
theorem ten_extra_pair_independent {v w : Fin 67} (hMiss : ¬ G.Adj v w) :
    G.IsIndepSet ({v, w} : Finset (Fin 67)) := by
  intro x hx y hy _ hxy
  simp only [mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
  · exact G.irrefl hxy
  · exact hMiss hxy
  · exact hMiss hxy.symm
  · exact G.irrefl hxy

open Classical in
private theorem Context.ten_grade_eight_extra_clique (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8) (hu3 : 3 ≤ spokes G H u) :
    G.IsClique (tenExtraNeighbors G u : Set (Fin 67)) := by
  intro x hx y hy hne
  by_contra hMiss
  let X : Finset (Fin 67) := {x, y}
  let B := univ.filter (Bare G u)
  let I := B ∪ X
  have hX : X ⊆ tenExtraNeighbors G u := by
    intro v hv
    rcases mem_insert.mp hv with rfl | hv
    · exact hx
    · rcases mem_singleton.mp hv with rfl
      exact hy
  obtain ⟨hI, hIcard, huI, hQ, hP, hj⟩ :=
    ten_bare_row_with_extras (H := H) u hX (ten_extra_pair_independent hMiss)
  change G.IsIndepSet I at hI
  change I.card = bareDegree G u + X.card at hIcard
  change bareContacts G (I \ H) u = spokes G H u at hQ
  change bareContacts G I u = bareDegree G u at hP
  change bareContacts G H u ≤ (I ∩ H).card at hj
  have hI10 : I.card = 10 := by simpa [X, hne, hu8] using hIcard
  have huOut : u ∈ H \ I := mem_sdiff.mpr ⟨hu, huI⟩
  have hFloor := c.ten_retained_floor hAlpha hI hI10
  have hRetained := c.ten_retained_rows hAlpha hSpokes hGrade hNoNineSix hI hI10 huOut
  have hContactSplit := bareContacts_partition (G := G) (I := I) (H := H) u
  have hCases : spokes G H u = 3 ∨ spokes G H u = 4 := by
    have := hRetained.1
    omega
  rcases hCases with hThree | hFour
  · have hSplit := bare_grade_spoke_split (G := G) (H := H) u
    have hMark := c.ten_six_spoke_marked_budget hSpokes hI hI10 huOut
    have hRaw := c.raw_with_excess_retained_degree hI
    have hGrades := sum_le_sum (s := I ∩ H) fun v hv =>
      grade_le_eight_add_deficit hSpokes hGrade hNoNineSix (mem_inter.mp hv).2
    rw [sum_add_distrib, sum_const, smul_eq_mul] at hGrades
    have hPart := card_sdiff_add_card_inter I H
    have hExtra := single_le_sum (s := univ \ I) (f := fun w => bareContacts G I w - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ u, huI⟩)
    omega
  · have hNoContact := (hRetained.2 (hQ.trans hFour)).2
    omega

open Classical in
theorem Context.ten_grade_eight_low_degree_bound (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u = 8) :
    ordinaryContacts G (lows H) u ≤ 8 ∧
      (ordinaryContacts G (lows H) u = 8 → spokes G H u = 6 ∧ G.degree u ≤ 10) := by
  let E := tenExtraNeighbors G u
  have hLow : spokes G H u + (E ∩ lows H).card = ordinaryContacts G (lows H) u :=
    ten_extra_low_neighbor_partition u
  have hX : (E ∩ lows H).card ≤ E.card := card_le_card inter_subset_left
  have hSp := hSpokes u hu
  by_cases hu3 : 3 ≤ spokes G H u
  · have hClique := c.ten_grade_eight_extra_clique hAlpha hSpokes hGrade hNoNineSix hu hu8 hu3
    have hE : E.card ≤ 2 := c.ten_extra_clique_card_le_two Subset.rfl hClique
    have hOrd : bareDegree G u + E.card = G.degree u := ten_extra_neighbor_partition u
    omega
  · have hSmall (T : Finset (Fin 67)) (hT : T ⊆ E) (hTInd : G.IsIndepSet T) :
        T.card ≤ 2 := by
      obtain ⟨hI, hIcard, _, _, _, _⟩ := ten_bare_row_with_extras (H := H) u hT hTInd
      have hUpper := hI.card_le_indepNum
      have hBound : bareDegree G u + T.card ≤ G.indepNum := hIcard.symm.trans_le hUpper
      omega
    have hE := triangleFree_independentTwo_card_le_five (G := G)
      (c.ten_extra_neighbors_triangle_free (u := u) (X := E) Subset.rfl) hSmall
    omega

open Classical in
theorem Context.ten_no_nine_of_width_at_most_one_of_grade_nine (c : Context G H)
    (hAlpha : G.indepNum = 10) (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI9 : I.card = 9)
    (hWidth : (I ∩ H).card ≤ 1) : False := by
  have hLocal : OrdinaryLocal G I := by
    by_contra hNonlocal
    obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hI hNonlocal
    have hJ10 : J.card = 10 := by rw [hStep.size, hI9]
    have := c.ten_maximum_width_ge_four_of_grade_le_nine hAlpha hGrade hJ hJ10
    have := step_high_bound (H := H) hStep
    omega
  have hFloor := c.local_rank_floor hI hLocal (by omega) (by omega)
  simp [rankFloor, hI9] at hFloor
  have hRaw := c.raw_with_excess_retained_degree hI
  have hSum := sum_le_sum (s := I ∩ H) fun v hv => hGrade v (mem_inter.mp hv).2
  rw [sum_const, smul_eq_mul] at hSum
  have hPart := card_sdiff_add_card_inter I H
  omega

open Classical in
theorem Context.ten_lower_grade_low_degree_bound (c : Context G H)
    (hAlpha : G.indepNum = 10)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 6)
    (hGrade : ∀ v ∈ H, bareDegree G v ≤ 9)
    (hNoNineSix : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 6)
    {u : Fin 67} (hu : u ∈ H) (hu8 : bareDegree G u ≤ 8) :
    ordinaryContacts G (lows H) u ≤ 11 := by
  by_cases huEq : bareDegree G u = 8
  · exact (c.ten_grade_eight_low_degree_bound hAlpha hSpokes hGrade hNoNineSix hu huEq).1.trans
      (by decide)
  by_cases huHigh : 2 ≤ bareContacts G H u
  · have hOrd := ordinary_degree_high_low_partition G H u
    change ordinaryContacts G (lows H) u + ordinaryContacts G H u = G.degree u at hOrd
    have hLE : bareContacts G H u ≤ ordinaryContacts G H u :=
      card_le_card (fun v hv => mem_filter.mpr ⟨(mem_filter.mp hv).1, (mem_filter.mp hv).2.1⟩)
    have := c.degree u
    omega
  · let E := tenExtraNeighbors G u ∩ lows H
    have hLow : spokes G H u + E.card = ordinaryContacts G (lows H) u :=
      ten_extra_low_neighbor_partition u
    have hSmall (T : Finset (Fin 67)) (hT : T ⊆ E) (hTInd : G.IsIndepSet T) :
        T.card ≤ 2 := by
      by_contra! hLarge
      obtain ⟨X, hXT, hX3⟩ := exists_subset_card_eq (show 3 ≤ T.card by omega)
      have hXE := hXT.trans hT
      let B := univ.filter (Bare G u)
      let I := B ∪ X
      obtain ⟨hI, hIcard, _, _, _, _⟩ := ten_bare_row_with_extras (H := H) u
        (hXE.trans inter_subset_left) (hTInd.mono (coe_subset.mpr hXT))
      change G.IsIndepSet I at hI
      change I.card = bareDegree G u + X.card at hIcard
      have hWidth : (I ∩ H).card = bareContacts G H u :=
        ten_bare_union_low_extras_width u (hXE.trans inter_subset_right)
      have hb := c.highGrade u hu
      have hCase : I.card = 9 ∨ I.card = 10 := by omega
      rcases hCase with hI9 | hI10
      · exact c.ten_no_nine_of_width_at_most_one_of_grade_nine hAlpha hGrade hI hI9 (by omega)
      · have := c.ten_maximum_width_ge_four_of_grade_le_nine hAlpha hGrade hI hI10
        omega
    have hE := triangleFree_independentTwo_card_le_five (G := G)
      (c.ten_extra_neighbors_triangle_free (u := u) (X := E) inter_subset_left) hSmall
    have := hSpokes u hu
    omega

#print axioms Context.ten_retained_rows
#print axioms Context.ten_retained_three_width_four_profile
#print axioms Context.ten_grade_nine_high_edges_bare
#print axioms Context.ten_grade_nine_pure_of_three_spokes
#print axioms Context.ten_grade_nine_low_degree_bound
#print axioms Context.ten_grade_eight_low_degree_bound
#print axioms Context.ten_lower_grade_low_degree_bound

end Erdos151.Order67.ElevenHighThirteen
