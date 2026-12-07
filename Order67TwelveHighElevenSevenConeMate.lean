import Order67TwelveHighElevenSevenConeCrossings

/-! The exceptional mate case for a mixed private pair. -/
namespace Erdos151.Order67.TwelveHighEleven

open Finset SimpleGraph
open ElevenHighThirteen (spokes effective bare_grade_spoke_split low_bare_contacts_after_enlargement
  step_high_bound retained_center_contact center_omitted_of_positive_low_bare_contacts)
open ManyHigh (bareRow bare_row_cut markedShortage)
open TwelveHighUpper (sevenSpokeLoss bare_row_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

private theorem bare_mate_symm {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨w, hwy, hwx⟩ => h.2 ⟨w, hwx, hwy⟩⟩

open Classical in
private theorem bare_mono_mate {U V : Finset (Fin 67)} (h : U ⊆ V) (w : Fin 67) :
    bareContacts G U w ≤ bareContacts G V w := card_le_card (filter_subset_filter _ h)

open Classical in
private theorem bare_pos_of_mem {V : Finset (Fin 67)} {w x : Fin 67} (hx : x ∈ V) (h : Bare G w x) :
    0 < bareContacts G V w := card_pos.mpr ⟨x, mem_filter.mpr ⟨hx, h⟩⟩

open Classical in
private theorem bare_filter_zero_mate {S : Finset (Fin 67)} {v : Fin 67}
    (h : ∀ w ∈ S, ¬ Bare G v w) : bareContacts G S v = 0 := by
  change (S.filter (Bare G v)).card = 0
  exact card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr fun w hw =>
    h w (mem_filter.mp hw).1 (mem_filter.mp hw).2)

open Classical in
private theorem bare_all_of_card_mate {S T : Finset (Fin 67)} {v : Fin 67}
    (hIn : S.filter (Bare G v) ⊆ T) (hLarge : T.card ≤ bareContacts G S v) :
    ∀ w ∈ T, Bare G v w := by
  have hEq := eq_of_subset_of_card_le hIn hLarge
  exact fun w hw => (mem_filter.mp (hEq.symm ▸ hw)).2

open Classical in
theorem SevenContext.mixed_cone_mate_impossible (c : SevenContext G H)
    {v p : Fin 67} {I : Finset (Fin 67)} (hv : v ∈ H) (hp : p ∈ H)
    (hvp : Bare G v p) (hv8 : bareDegree G v = 8) (hv7 : spokes G H v = 7)
    (hOnly : ∀ w ∈ H, Bare G v w → w = p) (h : MixedConeTen G H v p I) : False := by
  let B := bareRow G p
  let S := B ∩ H
  let D := S.erase v
  let W := H \ insert p S
  let A := (I ∩ H).erase p
  let Z := W \ A
  have hqp := c.mixed_cone_exceptional_is_mate hv hp hvp hOnly h
  obtain ⟨hSAt, hWAt, hLocal⟩ := c.mixed_cone_exceptional_high_spokes hv hOnly h
  simp only [hqp] at hSAt hWAt hLocal
  change ∀ w ∈ D, bareContacts G A w = 1 ∧ spokes G H w ≤ 6 at hSAt
  change ∀ w ∈ W \ I, w ≠ v → bareContacts G A w = 2 at hWAt
  change OrdinaryLocal G B at hLocal
  have hp10 : bareDegree G p = 10 := by simpa [hqp] using h.exceptional_grade
  have hp4 : spokes G H p = 4 := by simpa [hqp] using h.exceptional_spokes
  have hpI : p ∈ I := h.mate
  have hpS : p ∉ S := fun hw => G.irrefl (mem_filter.mp (mem_inter.mp hw).1).2.1
  have hB : G.IsIndepSet B := bareNeighbors_independent G univ p
  have hB10 : B.card = 10 := hp10
  have hpB : p ∉ B := fun h => G.irrefl (mem_filter.mp h).2.1
  have hS6 : S.card = 6 := by
    have hCut := (bare_row_cut (G := G) (H := H) p).1
    change S.card + spokes G H p = B.card at hCut
    omega
  have hvS : v ∈ S := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, bare_mate_symm hvp⟩, hv⟩
  have hD5 : D.card = 5 := by rw [show D = S.erase v from rfl, card_erase_of_mem hvS, hS6]
  have hA3 : A.card = 3 := by
    rw [show A = (I ∩ H).erase p from rfl, card_erase_of_mem (mem_inter.mpr ⟨hpI, hp⟩), h.width]
  have hW5 : W.card = 5 := by
    have hPart := card_sdiff_add_card_eq_card (insert_subset hp (show S ⊆ H from inter_subset_right))
    change W.card + (insert p S).card = H.card at hPart
    rw [card_insert_of_notMem hpS, hS6, c.twelve] at hPart
    omega
  have hpA : p ∉ A := notMem_erase _ _
  have hAIn : A ⊆ W := by
    intro w hw
    obtain ⟨hwp, hwS⟩ := mem_erase.mp hw
    obtain ⟨hwI, hwH⟩ := mem_inter.mp hwS
    refine mem_sdiff.mpr ⟨hwH, ?_⟩
    intro hwP
    rcases mem_insert.mp hwP with hEq | hwS
    · exact hwp hEq
    · have he := (mem_filter.mp (mem_inter.mp hwS).1).2.1
      exact h.indep hpI hwI he.ne he
  have hZ2 : Z.card = 2 := by
    have hPart := card_sdiff_add_card_eq_card hAIn
    change Z.card + A.card = W.card at hPart
    omega
  have hADeg (w : Fin 67) (hw : w ∈ A) : bareDegree G w = 9 ∧ spokes G H w = 6 := by
    have hwNe := ne_of_mem_erase hw
    apply h.other_grade w (mem_of_mem_erase hw)
    simpa [hqp] using hwNe
  have hZCon (w : Fin 67) (hw : w ∈ Z) : bareContacts G A w = 2 := by
    obtain ⟨hwW, hwA⟩ := mem_sdiff.mp hw
    obtain ⟨hwH, hwS⟩ := mem_sdiff.mp hwW
    have hwI : w ∉ I := fun hh => hwA (mem_erase.mpr ⟨fun he => hwS (mem_insert.mpr (Or.inl he)),
      mem_inter.mpr ⟨hh, hwH⟩⟩)
    have hwv : w ≠ v := fun he => hwS (he.symm ▸ mem_insert_of_mem hvS)
    exact hWAt w (mem_sdiff.mpr ⟨hwW, hwI⟩) hwv
  have hvA : bareContacts G A v = 0 := bare_filter_zero_mate (fun w hw he => hpA ((hOnly w
    (mem_inter.mp (mem_of_mem_erase hw)).2 he) ▸ hw))
  have hInc : (∑ w ∈ A, bareContacts G S w) = 5 := by
    rw [sum_bareContacts_comm]
    have hSum : (∑ w ∈ D, bareContacts G A w) = 5 := by
      rw [show (∑ w ∈ D, bareContacts G A w) = ∑ _w ∈ D, (1 : Nat) from sum_congr rfl
        (fun w hw => (hSAt w hw).1)]
      simp [hD5]
    have hPart := sum_erase_add S (bareContacts G A) hvS
    change (∑ w ∈ D, bareContacts G A w) + bareContacts G A v = ∑ w ∈ S, bareContacts G A w at hPart
    omega
  have hFloor : 63 ≤ effective G B := effective_floor_at_local_ten c.fourFree c.no14 hB hLocal hB10
  have hKeep := bare_row_low_contacts (G := G) (H := H) (u := p)
  change spokes G H p ≤ bareContacts G (B \ H) p at hKeep
  have hMark := c.toContext.seven_marked_budget_with_shortage c.spokesCap hB (mem_sdiff.mpr ⟨hp, hpB⟩)
  have hLossD (w : Fin 67) (hw : w ∈ D) : 1 ≤ 7 - spokes G H w := by have := (hSAt w hw).2; omega
  have hLoss := sum_le_sum hLossD
  have hSumD := sum_le_sum_of_subset_of_nonneg (f := fun w => 7 - spokes G H w)
    (erase_subset v S) (fun _ _ _ => Nat.zero_le _)
  change (∑ w ∈ D, (7 - spokes G H w)) ≤ sevenSpokeLoss G H B at hSumD
  simp [hD5] at hLoss
  have hShortBound : markedShortage G H B p ≤ 2 := by omega
  have hWEq : (H \ B).erase p = W := by
    ext w
    simp only [W, S, mem_erase, mem_sdiff, mem_insert, mem_inter]
    tauto
  have hShortEq : ∑ w ∈ W, (2 - bareContacts G S w) = markedShortage G H B p := by
    unfold markedShortage
    rw [hWEq]
  have hSBare (w : Fin 67) (hw : w ∈ S) : bareDegree G w ≤ 9 := by
    by_cases hwv : w = v
    · subst w; omega
    have hwD : w ∈ D := mem_erase.mpr ⟨hwv, hw⟩
    have hwH := (mem_inter.mp hw).2
    have hTop := c.highGrade w hwH
    by_contra! hBig
    have hw10 : bareDegree G w = 10 := by omega
    have hC := c.tenSpokes w hwH hw10
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    have hSub : H.filter (Bare G w) ⊆ H \ S := by
      intro x hx
      obtain ⟨hxH, he⟩ := mem_filter.mp hx
      exact mem_sdiff.mpr ⟨hxH, fun hxS => hB (mem_inter.mp hw).1 (mem_inter.mp hxS).1 he.1.ne he.1⟩
    have hPart := card_sdiff_add_card_eq_card (show S ⊆ H from inter_subset_right)
    rw [c.twelve, hS6] at hPart
    have hFull := bare_all_of_card_mate hSub (by omega : (H \ S).card ≤ bareContacts G H w)
    have hAll : A.filter (Bare G w) = A := by
      apply filter_eq_self.mpr
      intro x hx
      obtain ⟨hxH, hxS⟩ := mem_sdiff.mp (hAIn hx)
      exact hFull x (mem_sdiff.mpr ⟨hxH, fun ht => hxS (mem_insert_of_mem ht)⟩)
    have hCross := (hSAt w hwD).1
    change (A.filter (Bare G w)).card = 1 at hCross
    rw [hAll, hA3] at hCross
    omega
  have hWBare (w : Fin 67) (hw : w ∈ W) : bareDegree G w ≤ 9 := by
    by_cases hwA : w ∈ A
    · exact (hADeg w hwA).1.le
    have hwZ : w ∈ Z := mem_sdiff.mpr ⟨hw, hwA⟩
    have hwH := (mem_sdiff.mp hw).1
    have hTop := c.highGrade w hwH
    by_contra! hBig
    have hw10 : bareDegree G w = 10 := by omega
    have hC := c.tenSpokes w hwH hw10
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    have hDg : 6 ≤ bareContacts G H w := by omega
    have hz1 : (Z.erase w).card = 1 := by rw [card_erase_of_mem hwZ, hZ2]
    obtain ⟨z, hz⟩ := card_eq_one.mp hz1
    have hzZ : z ∈ Z := by
      have : z ∈ Z.erase w := by rw [hz]; exact mem_singleton_self z
      exact mem_of_mem_erase this
    have hSub : H.filter (Bare G w) ⊆ (S.filter (Bare G w) ∪ A.filter (Bare G w)) ∪ {z} := by
      intro x hx
      obtain ⟨hxH, he⟩ := mem_filter.mp hx
      by_cases hxS : x ∈ S
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hxS, he⟩))
      by_cases hxA : x ∈ A
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hxA, he⟩))
      have hxp : x ≠ p := fun eq => (mem_sdiff.mp hw).2 (mem_insert_of_mem
        (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, bare_mate_symm (eq ▸ he)⟩, hwH⟩))
      have hxW : x ∈ W := mem_sdiff.mpr ⟨hxH, fun he => (mem_insert.mp he).elim hxp hxS⟩
      have hxZ : x ∈ Z.erase w := mem_erase.mpr ⟨he.1.ne.symm, mem_sdiff.mpr ⟨hxW, hxA⟩⟩
      exact mem_union_right _ (hz ▸ hxZ)
    have hSum1 := card_le_card hSub
    have hSum2 := card_union_le (S.filter (Bare G w) ∪ A.filter (Bare G w)) ({z} : Finset (Fin 67))
    have hSum3 := card_union_le (S.filter (Bare G w)) (A.filter (Bare G w))
    have hCross := hZCon w hwZ
    change bareContacts G H w ≤ _ at hSum1
    rw [card_singleton] at hSum2
    change _ ≤ bareContacts G S w + bareContacts G A w at hSum3
    have hW3 : 3 ≤ bareContacts G S w := by omega
    let Q := S.filter (Bare G w)
    let R := A.filter (Bare G w)
    have hO1 : (A \ R).card = 1 := by
      have hPart := card_sdiff_add_card_eq_card (show R ⊆ A from filter_subset _ _)
      change R.card = 2 at hCross
      omega
    obtain ⟨a, ha⟩ := card_eq_one.mp hO1
    have haA : a ∈ A := by
      have hm : a ∈ A \ R := by rw [ha]; exact mem_singleton_self a
      exact (mem_sdiff.mp hm).1
    have hSDiff (x : Fin 67) (hx : x ∈ S) (hxw : Bare G w x) : x ∈ D := by
      refine mem_erase.mpr ⟨?_, hx⟩
      intro he
      subst x
      exact (mem_sdiff.mp hw).2 (mem_insert.mpr (Or.inl (hOnly w hwH (bare_mate_symm hxw))))
    have hQSub : Q ⊆ H.filter (Bare G a) := by
      intro x hx
      obtain ⟨hxS, hwx⟩ := mem_filter.mp hx
      have hAt := (hSAt x (hSDiff x hxS hwx)).1
      obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (A.filter (Bare G x)).card by
        change 0 < bareContacts G A x
        omega)
      obtain ⟨hbA, hxb⟩ := mem_filter.mp hb
      have hbR : b ∉ R := fun h => hwx.2 ⟨b, (mem_filter.mp h).2.1.symm, hxb.1.symm⟩
      have hbO : b ∈ A \ R := mem_sdiff.mpr ⟨hbA, hbR⟩
      rw [ha] at hbO
      have hba := mem_singleton.mp hbO
      exact mem_filter.mpr ⟨(mem_inter.mp hxS).2, hba ▸ bare_mate_symm hxb⟩
    have haCount : bareContacts G H a = 3 := by
      have hSplit := bare_grade_spoke_split (G := G) (H := H) a
      obtain ⟨hb, hc⟩ := hADeg a haA
      omega
    have hQEq : Q = H.filter (Bare G a) := eq_of_subset_of_card_le hQSub (by
      change bareContacts G H a ≤ bareContacts G S w
      omega)
    have hQ3 : bareContacts G S w = 3 := by
      have h := congrArg card hQEq
      change bareContacts G S w = bareContacts G H a at h
      omega
    have hWZ : Bare G w z := by
      by_contra hzW
      have hSmall : H.filter (Bare G w) ⊆ S.filter (Bare G w) ∪ A.filter (Bare G w) := by
        intro x hx
        rcases mem_union.mp (hSub hx) with hm | hm
        · exact hm
        · exact (hzW ((mem_singleton.mp hm) ▸ (mem_filter.mp hx).2)).elim
      have h1 := card_le_card hSmall
      change bareContacts G H w ≤ _ at h1
      change R.card = 2 at hCross
      change _ ≤ bareContacts G S w + R.card at hSum3
      omega
    have hZa : ¬ Bare G z a := by
      intro he
      have hZ : z ∈ H.filter (Bare G a) := mem_filter.mpr
        ⟨(mem_sdiff.mp (mem_sdiff.mp hzZ).1).1, bare_mate_symm he⟩
      rw [← hQEq] at hZ
      exact (mem_sdiff.mp (mem_sdiff.mp hzZ).1).2 (mem_insert_of_mem (mem_filter.mp hZ).1)
    have hZSelect : A.filter (Bare G z) = A.erase a := by
      apply eq_of_subset_of_card_le
      · intro x hx
        obtain ⟨hxA, he⟩ := mem_filter.mp hx
        exact mem_erase.mpr ⟨fun heq => hZa (heq ▸ he), hxA⟩
      · rw [card_erase_of_mem haA, hA3]
        exact (hZCon z hzZ).ge
    have hZZero : bareContacts G S z = 0 := by
      apply bare_filter_zero_mate
      intro x hx hzx
      have hzW := (mem_sdiff.mp hzZ).1
      have hzH := (mem_sdiff.mp hzW).1
      have hxD : x ∈ D := mem_erase.mpr ⟨fun he => (mem_sdiff.mp hzW).2
        (mem_insert.mpr (Or.inl (hOnly z hzH (bare_mate_symm (he ▸ hzx))))), hx⟩
      have hAt := (hSAt x hxD).1
      obtain ⟨b, hb⟩ := card_pos.mp (show 0 < (A.filter (Bare G x)).card by
        change 0 < bareContacts G A x
        omega)
      obtain ⟨hbA, hxb⟩ := mem_filter.mp hb
      have hba : b = a := by
        by_contra hNe
        have hb := mem_erase.mpr ⟨hNe, hbA⟩
        rw [← hZSelect] at hb
        exact hzx.2 ⟨b, (mem_filter.mp hb).2.1.symm, hxb.1.symm⟩
      have haEdge : Bare G a x := hba ▸ bare_mate_symm hxb
      have hxQ : x ∈ Q := hQEq.symm ▸ (mem_filter.mpr ⟨(mem_inter.mp hx).2, haEdge⟩ : x ∈ H.filter (Bare G a))
      exact hWZ.2 ⟨x, (mem_filter.mp hxQ).2.1.symm, hzx.1.symm⟩
    have haS : bareContacts G S a = 3 := by
      have hBound := bare_mono_mate (G := G) (show S ⊆ H from inter_subset_right) a
      have hSubset : Q ⊆ S.filter (Bare G a) := fun x hx =>
        mem_filter.mpr ⟨(mem_filter.mp hx).1, (mem_filter.mp (hQSub hx)).2⟩
      have hLower := card_le_card hSubset
      change bareContacts G S w ≤ bareContacts G S a at hLower
      omega
    have hOtherAt (b : Fin 67) (hb : b ∈ A.erase a) : 2 ≤ bareContacts G S b := by
      have hbA := mem_of_mem_erase hb
      have hbNe : b ≠ z := fun he => (mem_sdiff.mp hzZ).2 (he ▸ hbA)
      have hBoth := add_le_sum (s := W) (f := fun x => 2 - bareContacts G S x)
        (fun _ _ => Nat.zero_le _) (hAIn hbA) (mem_sdiff.mp hzZ).1 hbNe
      rw [hShortEq] at hBoth
      omega
    have hOtherSum := sum_le_sum hOtherAt
    rw [sum_const, smul_eq_mul, card_erase_of_mem haA, hA3] at hOtherSum
    have hASplit := sum_erase_add A (bareContacts G S) haA
    omega
  have hBareP : bareContacts G B p = 10 := by
    change (B.filter (Bare G p)).card = 10
    rw [filter_eq_self.mpr (fun _ (hw : _ ∈ B) => (mem_filter.mp hw).2), hB10]
  have hCenterP := centered_excess hB hpB
  have hRawP := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound B
  have hCutP := card_sdiff_add_card_inter B H
  change (B \ H).card + S.card = B.card at hCutP
  change _ ≤ 5 * (B \ H).card + ∑ w ∈ S, bareDegree G w at hRawP
  have hHasA : ∃ u ∈ D, bareDegree G u = 9 ∧ spokes G H u = 6 := by
    by_contra hNone
    have hAt (w : Fin 67) (hw : w ∈ D) : bareDegree G w ≤ 7 + (7 - spokes G H w) := by
      have hGrade := hSBare w (mem_of_mem_erase hw)
      have hs := (hSAt w hw).2
      by_cases hn : bareDegree G w = 9
      · have hNo6 : spokes G H w ≠ 6 := fun he => hNone ⟨w, hw, hn, he⟩
        omega
      · omega
    have hSum := sum_le_sum hAt
    rw [sum_add_distrib, sum_const, smul_eq_mul, hD5] at hSum
    have hSplit := sum_erase_add S (bareDegree G) hvS
    change (∑ w ∈ D, bareDegree G w) + bareDegree G v = ∑ w ∈ S, bareDegree G w at hSplit
    omega
  obtain ⟨u, huD, hu9, hu6⟩ := hHasA
  have huS := mem_of_mem_erase huD
  have huH := (mem_inter.mp huS).2
  let U := bareRow G u
  have hU : G.IsIndepSet U := bareNeighbors_independent G univ u
  have hU9 : U.card = 9 := hu9
  have huU : u ∉ U := fun hw => G.irrefl (mem_filter.mp hw).2.1
  have hU3 : (U ∩ H).card = 3 := by
    have hCut := (bare_row_cut (G := G) (H := H) u).1
    change (U ∩ H).card + spokes G H u = bareDegree G u at hCut
    omega
  have hpU : p ∈ U := mem_filter.mpr ⟨mem_univ _, bare_mate_symm (mem_filter.mp (mem_inter.mp huS).1).2⟩
  have hOld (w : Fin 67) (hw : w ∈ U) : Bare G u w := (mem_filter.mp hw).2
  have hKeepU := bare_row_low_contacts (G := G) (H := H) (u := u)
  change spokes G H u ≤ bareContacts G (U \ H) u at hKeepU
  have hUBig : bareContacts G U u = 9 := by
    change (U.filter (Bare G u)).card = 9
    rw [filter_eq_self.mpr hOld, hU9]
  have hNotU : ¬ OrdinaryLocal G U := by
    intro hLocalU
    have hFloorU : 52 ≤ effective G U := effective_floor_at_local_nine c.fourFree c.no14 hU hLocalU hU9
    have hCenter := centered_excess hU huU
    have hEach (w : Fin 67) (hw : w ∈ U ∩ H) : bareDegree G w ≤ 9 + (if w = p then 1 else 0) := by
      by_cases hwp : w = p
      · subst w
        simp [hp10]
      · obtain ⟨hwU, hwH⟩ := mem_inter.mp hw
        have hwS : w ∉ S := fun hm => hB (mem_inter.mp huS).1 (mem_inter.mp hm).1
          (hOld w hwU).1.ne (hOld w hwU).1
        have hwW : w ∈ W := mem_sdiff.mpr ⟨hwH, fun hm => (mem_insert.mp hm).elim hwp hwS⟩
        simpa [hwp] using hWBare w hwW
    have hS := sum_le_sum hEach
    have hpUH : p ∈ U ∩ H := mem_inter.mpr ⟨hpU, hp⟩
    rw [sum_add_distrib, sum_const, smul_eq_mul, hU3, sum_ite_eq'] at hS
    rw [if_pos hpUH] at hS
    have hCutU := card_sdiff_add_card_inter U H
    have hRaw := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound U
    omega
  obtain ⟨J, hJ, hStep⟩ := exists_ordinary_enlargement_step hU hNotU
  have hJ10 : J.card = 10 := by have := hStep.size; omega
  have hWidth := step_high_bound (H := H) hStep
  have hKeep := low_bare_contacts_after_enlargement (H := H) u hStep
  have hChain : EnlargementChain U J 1 := .step hStep.size hStep.lost (.refl J)
  obtain ⟨huJ, hP⟩ := retained_center_contact hOld hJ hChain (by omega)
  change U.card - 1 ≤ bareContacts G J u at hP
  have hLocalJ : OrdinaryLocal G J := by
    by_contra hNot
    obtain ⟨K, hK, hNext⟩ := exists_ordinary_enlargement_step hJ hNot
    have hK11 : K.card = 11 := by have := hNext.size; omega
    have hWidthK := step_high_bound (H := H) hNext
    have hKeepK := low_bare_contacts_after_enlargement (H := H) u hNext
    have hTotal : bareContacts G (K \ H) u ≤ bareContacts G K u :=
      card_le_card (filter_subset_filter _ sdiff_subset)
    obtain ⟨hMarkK, hRawK⟩ := c.eleven_retained_budget huH hK hK11 (by omega)
    have hK7 : (K ∩ H).card = 7 := by omega
    have hChainK : EnlargementChain U K 2 := .step hStep.size hStep.lost (.step hNext.size hNext.lost (.refl K))
    have hRetain := (enlargement_chain_of_full_high_gain (H := H) hChainK (by omega)).1
    have hSub : U ∩ H ⊆ (K ∩ H).filter (Bare G u) := fun w hw =>
      mem_filter.mpr ⟨mem_inter.mpr ⟨hRetain hw, (mem_inter.mp hw).2⟩, hOld w (mem_inter.mp hw).1⟩
    have hHi := card_le_card hSub
    change (U ∩ H).card ≤ bareContacts G (K ∩ H) u at hHi
    have hTot := bareContacts_partition (G := G) (I := K) (H := H) u
    omega
  have hFloorJ : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLocalJ hJ10
  have hCenterJ := centered_excess hJ huJ
  have hRough := c.raw_ten_bound J
  have hMarkJ := (c.toContext.seven_upper c.spokesCap).no_eight_marked_budget c.spokesCap hJ
    (mem_sdiff.mpr ⟨huH, huJ⟩)
  have hW5 : (J ∩ H).card = 5 := by
    by_contra hNot
    have hW4 : (J ∩ H).card = 4 := by omega
    let T := (J ∩ H).filter (fun w => bareDegree G w = 10)
    have hAt (w : Fin 67) (hw : w ∈ J ∩ H) : bareDegree G w ≤ 9 + (if bareDegree G w = 10 then 1 else 0) := by
      have hTop := c.highGrade w (mem_inter.mp hw).2
      split <;> omega
    have hS := sum_le_sum hAt
    rw [sum_add_distrib, ← sum_filter, sum_const, sum_const, smul_eq_mul, smul_eq_mul, mul_one, hW4] at hS
    change _ ≤ 4 * 9 + T.card at hS
    have hRaw := (c.toContext.seven_upper c.spokesCap).many.raw_partition_bound J
    have hCut := card_sdiff_add_card_inter J H
    have hT3 : 3 ≤ T.card := by omega
    have hDef (w : Fin 67) (hw : w ∈ T) : 3 ≤ 7 - spokes G H w := by
      obtain ⟨hm, hb⟩ := mem_filter.mp hw
      have := c.tenSpokes w (mem_inter.mp hm).2 hb
      omega
    have hDefSum := sum_le_sum hDef
    rw [sum_const, smul_eq_mul] at hDefSum
    have hSub := sum_le_sum_of_subset_of_nonneg (f := fun w => 7 - spokes G H w)
      (show T ⊆ J ∩ H from filter_subset _ _) (fun _ _ _ => Nat.zero_le _)
    change _ ≤ sevenSpokeLoss G H J at hSub
    omega
  have hKeepHigh := (enlargement_chain_of_full_high_gain (H := H) hChain (by omega)).1
  have hpJ : p ∈ J := hKeepHigh (mem_inter.mpr ⟨hpU, hp⟩)
  have hWO (w : Fin 67) (hw : w ∈ W) : spokes G H w ≤ 6 := by
    by_cases hwA : w ∈ A
    · exact (hADeg w hwA).2.le
    have hwH := (mem_sdiff.mp hw).1
    have hTwo := hZCon w (mem_sdiff.mpr ⟨hw, hwA⟩)
    have hHigh : bareContacts G A w ≤ bareContacts G H w :=
      bare_mono_mate (fun x hx => (mem_inter.mp (mem_of_mem_erase hx)).2) w
    have hSplit := bare_grade_spoke_split (G := G) (H := H) w
    have hs := c.spokesCap w hwH
    by_cases h7 : spokes G H w = 7
    · have := c.sevenGrade w hwH h7
      omega
    · omega
  let F := (J ∩ H).erase p
  have hF4 : F.card = 4 := by
    rw [show F = (J ∩ H).erase p from rfl, card_erase_of_mem (mem_inter.mpr ⟨hpJ, hp⟩), hW5]
  have hDef (w : Fin 67) (hw : w ∈ F) : 1 ≤ 7 - spokes G H w := by
    obtain ⟨hwp, hm⟩ := mem_erase.mp hw
    obtain ⟨hwJ, hwH⟩ := mem_inter.mp hm
    have hwS : w ∉ S := fun he => hJ hpJ hwJ hwp.symm (mem_filter.mp (mem_inter.mp he).1).2.1
    have hwW : w ∈ W := mem_sdiff.mpr ⟨hwH, fun hx => (mem_insert.mp hx).elim hwp hwS⟩
    have := hWO w hwW
    omega
  have hSum := sum_le_sum hDef
  rw [sum_const, smul_eq_mul, hF4] at hSum
  have hPart := sum_erase_add (J ∩ H) (fun w => 7 - spokes G H w) (mem_inter.mpr ⟨hpJ, hp⟩)
  change (∑ w ∈ F, (7 - spokes G H w)) + (7 - spokes G H p) = sevenSpokeLoss G H J at hPart
  omega

#print axioms SevenContext.mixed_cone_mate_impossible

end Erdos151.Order67.TwelveHighEleven
