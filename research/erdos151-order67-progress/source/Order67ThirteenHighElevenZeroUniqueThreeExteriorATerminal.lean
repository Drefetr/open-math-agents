import Order67ThirteenHighElevenZeroUniqueThreeATripleProfile

/-! An exterior nine-seven high in the triple forces a saturated eleven-set. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_three_exterior_A_terminal
    {G : SimpleGraph (Fin 67)} {H U : Finset (Fin 67)} {p q x : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ v ∈ H, v ≠ p → bareDegree G v ≤ 10)
    (hOld : ∀ v ∈ H.filter (Bare G p), bareDegree G v ≤ 9)
    (hU : G.IsIndepSet U) (hU3 : U.card = 3)
    (hSub : U ⊆ H \ insert p (H.filter (Bare G p)))
    (hq : q ∈ U) (hq10 : bareDegree G q = 10) (hqSp : spokes G H q ≤ 5)
    (hUgrade : ∀ v ∈ U.erase q, bareDegree G v ≤ 9)
    (hx : x ∈ U.erase q) (hx9 : bareDegree G x = 9) (hx7 : spokes G H x = 7) :
    let S := H.filter (Bare G p)
    let W := H \ insert p S
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 11 ∧
      H.filter (Bare G x) ⊆ J ∧ J ∩ W = W.erase x ∧
      (J ∩ S).card = 3 ∧
      (∀ v ∈ J ∩ H, v ≠ q → bareDegree G v = 9 ∧ spokes G H v = 7) ∧
      spokes G H q = 5 := by
  intro S W
  let A := bareRow G x
  let R := A ∩ H
  have hxU := mem_of_mem_erase hx
  have hxW : x ∈ W := hSub hxU
  have hxH := (mem_sdiff.mp hxW).1
  have hA9 : A.card = 9 := (TwelveHighUpper.bare_row_card x).trans hx9
  have hR2 : R.card = 2 := by
    have h := (bare_row_cut (G := G) (H := H) x).1
    change R.card + spokes G H x = bareDegree G x at h
    omega
  have hS8 : S.card = 8 := by
    obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
    rw [hr] at h
    change S.card + spokes G H p = bareDegree G p at h
    omega
  have hW4 : W.card = 4 := by
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    change (H \ insert p S).card = 4
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS,hS8,hH]
  have hRest : (W \ U).card = 1 := by rw [card_sdiff_of_subset hSub,hW4,hU3]
  have hNotP : ¬ Bare G x p := by
    intro hb
    have hRev : Bare G p x := ⟨hb.1.symm,fun ⟨z,hzp,hzx⟩ => hb.2 ⟨z,hzx,hzp⟩⟩
    exact (mem_sdiff.mp hxW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hxH,hRev⟩))
  have hOldContact : ∃ v ∈ R, v ∈ S := by
    by_contra! hn
    have hSubRest : R ⊆ W \ U := by
      intro v hv
      obtain ⟨hvA,hvH⟩ := mem_inter.mp hv
      have hxv := (mem_filter.mp hvA).2
      have hvp : v ≠ p := fun he => hNotP (he ▸ hxv)
      have hvW : v ∈ W := mem_sdiff.mpr ⟨hvH,fun hm => (mem_insert.mp hm).elim hvp (hn v hv)⟩
      exact mem_sdiff.mpr ⟨hvW,fun hvU => hU hxU hvU hxv.1.ne hxv.1⟩
    have := card_le_card hSubRest
    omega
  obtain ⟨a,haR,haS⟩ := hOldContact
  have hpa := (mem_filter.mp haS).2
  have hAInd : G.IsIndepSet A := TwelveHighUpper.bare_row_independent x
  obtain ⟨I,hI,hStep⟩ := rank_eleven_unique_grade_eleven_nine_seven_has_step c hp11 hx9 hx7 hUnique
  have hGrade (v : Fin 67) (hv : v ∈ H) (hvp : v ≠ p) (hvq : v ≠ q)
      (hRestV : v ∉ W \ U) : bareDegree G v ≤ 9 := by
    by_cases hvS : v ∈ S
    · exact hOld v hvS
    have hvW : v ∈ W := mem_sdiff.mpr ⟨hv,fun hm => (mem_insert.mp hm).elim hvp hvS⟩
    have hvU : v ∈ U := by by_contra hn; exact hRestV (mem_sdiff.mpr ⟨hvW,hn⟩)
    exact hUgrade v (mem_erase.mpr ⟨hvq,hvU⟩)
  have hRawCap (B : Finset (Fin 67)) (k : ℕ)
      (hHigh : (∑ v ∈ B ∩ H, bareDegree G v) ≤ 9 * (B ∩ H).card + k) :
      (∑ v ∈ B, bareDegree G v) ≤ 5 * B.card + 4 * (B ∩ H).card + k := by
    have hLo := sum_le_sum (s := B \ H) (f := bareDegree G) (g := fun _ => 5)
      (fun v hv => c.lowGrade v (mem_sdiff.mp hv).2)
    rw [sum_const,smul_eq_mul] at hLo
    have hPart := card_sdiff_add_card_inter B H
    have hSplit := sum_sdiff (f := bareDegree G) (inter_subset_left : B ∩ H ⊆ B)
    rw [sdiff_inter_self_left] at hSplit
    omega
  have hTenCap (B : Finset (Fin 67)) :
      (∑ v ∈ B, bareDegree G v) ≤ 5 * B.card + 5 * (B ∩ H).card + 1 := by
    have hPt : ∀ v ∈ B ∩ H, bareDegree G v ≤ 10 + if v = p then 1 else 0 := by
      intro v hv
      by_cases he : v = p
      · simp [he,hp11]
      · simpa [he] using hUnique v (mem_inter.mp hv).2 he
    have h := sum_le_sum hPt
    rw [sum_add_distrib,sum_const,smul_eq_mul] at h
    simp only [sum_ite_eq'] at h
    have hHi : (∑ v ∈ B ∩ H, bareDegree G v) ≤ 10 * (B ∩ H).card + 1 := by
      split at h <;> omega
    have hRaw := hRawCap B ((B ∩ H).card + 1) (by omega)
    omega
  have hHigh2 (B : Finset (Fin 67)) (hpB : p ∉ B) :
      (∑ v ∈ B ∩ H, bareDegree G v) ≤ 9 * (B ∩ H).card + 2 := by
    have hPt : ∀ v ∈ B ∩ H, bareDegree G v ≤ 9 + (if v = q then 1 else 0) +
        (if v ∈ W \ U then 1 else 0) := by
      intro v hv
      obtain ⟨hvB,hvH⟩ := mem_inter.mp hv
      have hvp : v ≠ p := fun he => hpB (he ▸ hvB)
      by_cases hvq : v = q
      · have := hUnique v hvH hvp
        simp only [hvq,if_true]
        omega
      · by_cases hvRest : v ∈ W \ U
        · have := hUnique v hvH hvp
          simp [hvq,hvRest] at *
          omega
        · simpa [hvq,hvRest] using hGrade v hvH hvp hvq hvRest
    have h := sum_le_sum hPt
    rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,←sum_filter (p := fun v => v ∈ W \ U),
      sum_const,smul_eq_mul,mul_one] at h
    have hFilt : ((B ∩ H).filter (fun v => v ∈ W \ U)).card ≤ 1 :=
      (card_le_card (fun v hv => (mem_filter.mp hv).2)).trans_eq hRest
    simp only [sum_ite_eq'] at h
    split at h <;> omega
  have hContact {B : Finset (Fin 67)} {m : ℕ} (hc : EnlargementChain A B m) :
      9 ≤ bareContacts G B x + m := by
    have hKeep : A ∩ B ⊆ B.filter (Bare G x) := fun v hv =>
      mem_filter.mpr ⟨(mem_inter.mp hv).2,(mem_filter.mp (mem_inter.mp hv).1).2⟩
    have h := card_le_card hKeep
    change _ ≤ bareContacts G B x at h
    have hPart := card_sdiff_add_card_inter A B
    have hLost := (enlargement_chain_bounds hc).2.1
    omega
  have hOmitted {B : Finset (Fin 67)} (hB : G.IsIndepSet B) (hr : 0 < bareContacts G B x) :
      x ∉ B := by
    intro hxB
    obtain ⟨v,hv⟩ := card_pos.mp (show 0 < (B.filter (Bare G x)).card from hr)
    have hb := (mem_filter.mp hv).2
    exact hB hxB (mem_filter.mp hv).1 hb.1.ne hb.1
  have hI10 : I.card = 10 := hStep.size.trans (by rw [hA9])
  have hOne : EnlargementChain A I 1 := .step hStep.size hStep.lost (.refl I)
  have hIWidth := enlargement_chain_high_count (H := H) hOne
  change (I ∩ H).card + (R \ I).card ≤ R.card + 2 * 1 at hIWidth
  have hIContact := hContact hOne
  have hxI := hOmitted hI (by omega)
  have hINonlocal : ¬ OrdinaryLocal G I := by
    intro hLoc
    have he := effective_floor_at_local_ten c.fourFree c.no14 hI hLoc hI10
    change 63 ≤ effective G I at he
    have hEx := single_le_sum (s := univ \ I) (f := fun v => bareContacts G I v - 2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ x,hxI⟩)
    have hRaw := bareDegree_sum_eq_effective_add_excess hI
    change (∑ v ∈ I, bareDegree G v) = effective G I +
      ∑ v ∈ univ \ I, (bareContacts G I v - 2) at hRaw
    have hCap := hTenCap I
    have hWidth4 : (I ∩ H).card = 4 := by omega
    have hKeep : R ⊆ I := by
      apply sdiff_eq_empty_iff_subset.mp
      apply card_eq_zero.mp
      omega
    have hpI : p ∉ I := fun h => hI h (hKeep haR) hpa.1.ne hpa.1
    have hCap' := hRawCap I 2 (hHigh2 I hpI)
    omega
  obtain ⟨J,hJ,hNext⟩ := exists_ordinary_enlargement_step hI hINonlocal
  have hChain : EnlargementChain A J 2 :=
    .step hStep.size hStep.lost (.step hNext.size hNext.lost (.refl J))
  have hJ11 : J.card = 11 := hNext.size.trans (by rw [hI10])
  have hJContact := hContact hChain
  have hxJ := hOmitted hJ (by omega)
  have hWidth := enlargement_chain_high_count (H := H) hChain
  change (J ∩ H).card + (R \ J).card ≤ R.card + 2 * 2 at hWidth
  let L := A \ H
  have hL7 : L.card = 7 := by
    have h := card_sdiff_add_card_inter A H
    change L.card + R.card = A.card at h
    omega
  have hRet := enlargement_chain_retains_lows hChain
    (show R ⊆ A from inter_subset_left) (show L ⊆ A from sdiff_subset)
    (Finset.disjoint_left.mpr (fun v hvR hvL => (mem_sdiff.mp hvL).2 (mem_inter.mp hvR).2))
  have hLowSub : L ∩ J ⊆ (J \ H).filter (Bare G x) := by
    intro v hv
    obtain ⟨hvA,hvH⟩ := mem_sdiff.mp (mem_inter.mp hv).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨(mem_inter.mp hv).2,hvH⟩,(mem_filter.mp hvA).2⟩
  have hLow := card_le_card hLowSub
  change _ ≤ bareContacts G (J \ H) x at hLow
  have hLow5 : 5 ≤ bareContacts G (J \ H) x := by omega
  have hJLoc := ordinary_local_of_maximum_independent hJ (hJ11.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_eleven c.fourFree c.no14 hJ hJLoc hJ11
  change 74 ≤ effective G J at hFloor
  have hEmpty : isolates G H = ∅ := card_eq_zero.mp hZero
  have hIso : ∀ v ∈ isolates G H, ∀ w ∈ H, ¬ G.Adj v w := by rw [hEmpty]; simp
  have hBudget := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hxH,hxJ⟩)
  simp [hEmpty,hJ11] at hBudget
  change effective G J + bareContacts G (J \ H) x + sevenDeficit G H J ≤ 81 at hBudget
  let T := J ∩ H
  let d := fun v : Fin 67 => 7 - spokes G H v
  have hD : (∑ v ∈ T, d v) ≤ 2 := by
    change sevenDeficit G H J ≤ 2
    omega
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change (∑ v ∈ J, bareDegree G v) = effective G J +
    ∑ v ∈ univ \ J, (bareContacts G J v - 2) at hRaw
  have hxOut : x ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hxJ⟩
  have hxEx := single_le_sum (s := univ \ J) (f := fun v => bareContacts G J v - 2)
    (fun _ _ => Nat.zero_le _) hxOut
  have hCap2 := rank_eleven_isolated_raw_deficit_cap (I := J) c hH hAlpha hIso
  simp [hEmpty,hJ11] at hCap2
  have hT6 : T.card = 6 := by
    change (∑ v ∈ J, bareDegree G v) ≤ 55 + 4 * T.card + sevenDeficit G H J at hCap2
    change T.card + (R \ J).card ≤ R.card + 2 * 2 at hWidth
    change (∑ v ∈ T, d v) ≤ 2 at hD
    have hD' : sevenDeficit G H J ≤ 2 := hD
    omega
  have hKeep : R ⊆ J := by
    apply sdiff_eq_empty_iff_subset.mp
    apply card_eq_zero.mp
    change T.card + (R \ J).card ≤ R.card + 2 * 2 at hWidth
    omega
  have hpJ : p ∉ J := fun h => hJ h (hKeep haR) hpa.1.ne hpa.1
  have hOneTen : (T.filter (fun v => bareDegree G v = 10)).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro v hv z hz
    obtain ⟨hvT,hv10⟩ := mem_filter.mp hv
    obtain ⟨hzT,hz10⟩ := mem_filter.mp hz
    obtain ⟨hvJ,hvH⟩ := mem_inter.mp hvT
    obtain ⟨hzJ,hzH⟩ := mem_inter.mp hzT
    have hvp : v ≠ p := fun he => hpJ (he ▸ hvJ)
    have hzp : z ≠ p := fun he => hpJ (he ▸ hzJ)
    have hCost : ∀ y ∈ H, bareDegree G y = 10 → 1 ≤ d y := by
      intro y hy hy10
      have hAt := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hy
      change _ ≤ 9 + d y at hAt
      omega
    by_contra hne
    have hPair : ({v,z} : Finset (Fin 67)) ⊆ T :=
      insert_subset hvT (singleton_subset_iff.mpr hzT)
    have hDpair := sum_le_sum_of_subset_of_nonneg (f := d) hPair (fun _ _ _ => Nat.zero_le _)
    rw [sum_insert (by simpa using hne),sum_singleton] at hDpair
    have hvD := hCost v hvH hv10
    have hzD := hCost z hzH hz10
    have hqD : 2 ≤ d q := by dsimp [d]; omega
    have hvq : v ≠ q := by intro e; rw [e] at hDpair; omega
    have hzq : z ≠ q := by intro e; rw [e] at hDpair; omega
    have hvR : v ∈ W \ U := by by_contra hn; have := hGrade v hvH hvp hvq hn; omega
    have hzR : z ∈ W \ U := by by_contra hn; have := hGrade z hzH hzp hzq hn; omega
    exact hne (Finset.card_le_one.mp (by omega : (W \ U).card ≤ 1) v hvR z hzR)
  have hHigh : (∑ v ∈ T, bareDegree G v) ≤ 9 * T.card + 1 := by
    have hPt : ∀ v ∈ T, bareDegree G v ≤ 9 + if bareDegree G v = 10 then 1 else 0 := by
      intro v hv
      obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
      have hAt := hUnique v hvH (fun h => hpJ (h ▸ hvJ))
      split <;> omega
    have h := sum_le_sum hPt
    rw [sum_add_distrib,sum_const,smul_eq_mul,←sum_filter,sum_const,smul_eq_mul,mul_one] at h
    omega
  have hJCap := hRawCap J 1 hHigh
  change _ ≤ 5 * J.card + 4 * T.card + 1 at hJCap
  have hpx : p ≠ x := fun he => (mem_sdiff.mp hxW).2 (he ▸ mem_insert_self p S)
  have hpOut : p ∈ univ \ J := mem_sdiff.mpr ⟨mem_univ _,hpJ⟩
  have hPair : ({p,x} : Finset (Fin 67)) ⊆ univ \ J :=
    insert_subset hpOut (singleton_subset_iff.mpr hxOut)
  have hEx := sum_le_sum_of_subset_of_nonneg (f := fun v => bareContacts G J v - 2)
    hPair (fun _ _ _ => Nat.zero_le _)
  rw [sum_insert (by simpa using hpx),sum_singleton] at hEx
  have hSContact : (J ∩ S).card ≤ bareContacts G J p := by
    apply card_le_card
    intro v hv
    obtain ⟨hvJ,hvS⟩ := mem_inter.mp hv
    exact mem_filter.mpr ⟨hvJ,(mem_filter.mp hvS).2⟩
  have hSCap : (J ∩ S).card ≤ 3 := by omega
  have hJParts : T = (J ∩ S) ∪ (J ∩ W) := by
    ext v
    constructor
    · intro hv
      obtain ⟨hvJ,hvH⟩ := mem_inter.mp hv
      by_cases hvS : v ∈ S
      · exact mem_union_left _ (mem_inter.mpr ⟨hvJ,hvS⟩)
      · have hvp : v ≠ p := fun he => hpJ (he ▸ hvJ)
        have hvW : v ∈ W := mem_sdiff.mpr ⟨hvH,fun hm => (mem_insert.mp hm).elim hvp hvS⟩
        exact mem_union_right _ (mem_inter.mpr ⟨hvJ,hvW⟩)
    · intro hv
      rcases mem_union.mp hv with h | h
      · exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_filter.mp (mem_inter.mp h).2).1⟩
      · exact mem_inter.mpr ⟨(mem_inter.mp h).1,(mem_sdiff.mp (mem_inter.mp h).2).1⟩
  have hDisj : Disjoint (J ∩ S) (J ∩ W) := Finset.disjoint_left.mpr fun v hvS hvW =>
    (mem_sdiff.mp (mem_inter.mp hvW).2).2 (mem_insert_of_mem (mem_inter.mp hvS).2)
  have hCount : T.card = (J ∩ S).card + (J ∩ W).card := by rw [hJParts,card_union_of_disjoint hDisj]
  have hWSub : J ∩ W ⊆ W.erase x := fun v hv =>
    mem_erase.mpr ⟨fun h => hxJ (h ▸ (mem_inter.mp hv).1),(mem_inter.mp hv).2⟩
  have hW3 : (W.erase x).card = 3 := by rw [card_erase_of_mem hxW,hW4]
  have hWCap := card_le_card hWSub
  have hJWEq : J ∩ W = W.erase x := eq_of_subset_of_card_le hWSub (by omega)
  have hS3 : (J ∩ S).card = 3 := by omega
  have hqx : q ≠ x := (ne_of_mem_erase hx).symm
  have hqJ : q ∈ J := by
    have h : q ∈ W.erase x := mem_erase.mpr ⟨hqx,hSub hq⟩
    rw [←hJWEq] at h
    exact (mem_inter.mp h).1
  have hqT : q ∈ T := mem_inter.mpr ⟨hqJ,(mem_sdiff.mp (hSub hq)).1⟩
  have hqDelta := sum_erase_add T d hqT
  change (∑ v ∈ T.erase q, d v) + (7 - spokes G H q) = ∑ v ∈ T, d v at hqDelta
  have hq5 : spokes G H q = 5 := by omega
  have hRestD : (∑ v ∈ T.erase q, d v) = 0 := by omega
  have hRawLower : 80 ≤ ∑ v ∈ J, bareDegree G v := by omega
  have hOthers : ∀ v ∈ T, v ≠ q → d v = 0 := by
    intro v hv hne
    have h := single_le_sum (s := T.erase q) (f := d) (fun _ _ => Nat.zero_le _)
      (mem_erase.mpr ⟨hne,hv⟩)
    omega
  have hGradeBound : ∀ v ∈ T, bareDegree G v ≤ 9 + if v = q then 1 else 0 := by
    intro v hv
    by_cases hvq : v = q
    · simp [hvq,hq10]
    · have h := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha (mem_inter.mp hv).2
      change _ ≤ 9 + d v at h
      simp [hvq]
      have := hOthers v hv hvq
      omega
  have hTypes : ∀ v ∈ T, v ≠ q → bareDegree G v = 9 ∧ spokes G H v = 7 := by
    intro v hv hvq
    have hCost := hOthers v hv hvq
    have hVcap := hGradeBound v hv
    simp only [hvq,if_false,add_zero] at hVcap
    have hV9 : bareDegree G v = 9 := by
      by_contra hne
      have hs := sum_lt_sum hGradeBound ⟨v,hv,by simp [hvq]; omega⟩
      rw [sum_add_distrib,sum_const,smul_eq_mul] at hs
      simp [hqT] at hs
      have hCap := hRawCap J 0 (by
        change (∑ v ∈ T, bareDegree G v) ≤ 9 * T.card + 0
        omega)
      change _ ≤ 5 * J.card + 4 * T.card + 0 at hCap
      omega
    have hvH := (mem_inter.mp hv).2
    have hvSp := c.spokesCap v hvH
    have hne8 : spokes G H v ≠ 8 := by
      intro he
      have : 0 < (isolates G H).card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hvH,he⟩⟩
      omega
    dsimp [d] at hCost
    exact ⟨hV9,by omega⟩
  refine ⟨J,hJ,hJ11,?_,hJWEq,hS3,hTypes,hq5⟩
  intro v hv
  obtain ⟨hvH,hxv⟩ := mem_filter.mp hv
  exact hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hxv⟩,hvH⟩)

#print axioms rank_eleven_zero_unique_three_exterior_A_terminal
end Erdos151.Order67
