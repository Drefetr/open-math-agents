import Order67ThirteenHighTenSelectedMateDeltaFiveDeficientCycleRound4
import Order67ThirteenHighTenSelectedMateSuccessorRawSixtyNineCycleRound4
import Order67ThirteenHighTenSelectedMateFiveSpokeTwoHighSuccessorRound4
/-! In the actual delta-five deficient-mate branch, the low-row private swap cannot add root plus a low-grade high. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_low_private_root_low_grade_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y p a : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 5)
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32)
    (ha : a ∈ bareRow G y \ H)
    (hpH : p ∈ H) (hpGrade : bareDegree G p ≤ 8) (hpv : p ≠ v)
    (hvPrivate : OrdinaryPrivateAt G (bareRow G y) a v)
    (hpPrivate : OrdinaryPrivateAt G (bareRow G y) a p)
    (hVPmiss : ¬ G.Adj v p) : False := by
  let A := bareRow G y
  have haA : a ∈ A := (mem_sdiff.mp ha).1
  have haLow : a ∉ H := (mem_sdiff.mp ha).2
  have hyT := mem_of_mem_erase hy
  have hy9 := hOther y hyT (mem_erase.mp hy).1
  have hA9 : A.card = 9 := (bare_row_card y).trans hy9
  have hAind : G.IsIndepSet A := bare_row_independent y
  let J := insert v (insert p (A.erase a))
  obtain ⟨hJind,hJcard⟩ := Erdos151.Order67.AtMostFiveHigh.swap_two
    hAind haA hvPrivate hpPrivate hpv.symm hVPmiss
  have hJ10 : J.card = 10 := by change J.card = A.card + 1 at hJcard; omega
  have hRet : A.erase a ⊆ J := by
    intro q hq
    exact mem_insert_of_mem (mem_insert_of_mem hq)
  have hRet8 : (A.erase a).card = 8 := by rw [card_erase_of_mem haA,hA9]
  have hyJ : y ∉ J := by
    intro hyJ
    obtain ⟨q,hq⟩ := card_pos.mp (by omega : 0 < (A.erase a).card)
    have hqJ := hRet hq
    have hyq := (mem_filter.mp (mem_of_mem_erase hq)).2
    exact hJind hyJ hqJ hyq.1.ne hyq.1
  have hyKeep : 8 ≤ bareContacts G J y := by
    have hsub : A.erase a ⊆ J.filter (Bare G y) := by
      intro q hq
      exact mem_filter.mpr ⟨hRet hq,(mem_filter.mp (mem_of_mem_erase hq)).2⟩
    have hh := card_le_card hsub
    change (A.erase a).card ≤ bareContacts G J y at hh
    omega
  have hRowsub : A ∩ H ⊆ J := by
    intro q hq
    have hqA := (mem_inter.mp hq).1
    have hqH := (mem_inter.mp hq).2
    have hne : q ≠ a := by intro he; subst q; exact haLow hqH
    exact hRet (mem_erase.mpr ⟨hne,hqA⟩)
  have hCut := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
  change (A ∩ H).card + spokes G H y = bareDegree G y at hCut
  have hALow : (A \ H).card = 5 := by
    have hh := card_sdiff_add_card_inter A H
    omega
  have hRetHigh : (A.erase a) ∩ H = A ∩ H := by
    ext q
    simp only [mem_inter,mem_erase]
    constructor
    · rintro ⟨⟨_,hqA⟩,hqH⟩; exact ⟨hqA,hqH⟩
    · rintro ⟨hqA,hqH⟩
      have hne : q ≠ a := by intro he; subst q; exact haLow hqH
      exact ⟨⟨hne,hqA⟩,hqH⟩
  have hRetLow : (A.erase a) \ H = (A \ H).erase a := by
    ext q; simp [and_left_comm,and_comm]
  have hRetLowCard : ((A.erase a) \ H).card = 4 := by
    rw [hRetLow,card_erase_of_mem ha,hALow]
  have hLowSum : (∑ q ∈ (A.erase a) \ H, bareDegree G q) ≤ 20 := by
    have hh := sum_le_sum (s := (A.erase a) \ H) (fun q hq => hLow q (mem_sdiff.mp hq).2)
    simpa [hRetLowCard,Nat.mul_comm] using hh
  have hRetSplit := sum_sdiff (f := bareDegree G)
    (show (A.erase a) ∩ H ⊆ A.erase a from inter_subset_left)
  rw [sdiff_inter_self_left,hRetHigh] at hRetSplit
  change (∑ q ∈ A ∩ H, bareDegree G q) ≤ 32 at hHighSum
  have hRetRaw : (∑ q ∈ A.erase a, bareDegree G q) ≤ 52 := by omega
  have hvNot : v ∉ insert p (A.erase a) := by
    intro hh
    rcases mem_insert.mp hh with he | he
    · exact hpv he.symm
    · exact hvPrivate.1 (mem_of_mem_erase he)
  have hpNot : p ∉ A.erase a := fun h => hpPrivate.1 (mem_of_mem_erase h)
  have hRawCap : (∑ q ∈ J, bareDegree G q) ≤ 69 := by
    change (∑ q ∈ insert v (insert p (A.erase a)), bareDegree G q) ≤ 69
    rw [sum_insert hvNot,sum_insert hpNot]
    have hv9 := hGrade v (mem_sdiff.mp hv).1
    have hp9 := hpGrade
    omega
  obtain ⟨y',hy',hy'5,hOther6⟩ := thirteen_ten_selected_delta_five_unique_five_spoke_round4
    hG hNo14 hAlpha hLow hGrade hSpokes hWidth hw hw7 hOther hDelta
  have hyEq : y' = y := by
    by_contra hne
    have hyRest : y ∈ ((K ∩ H).erase w).erase y' := mem_erase.mpr ⟨Ne.symm hne,hy⟩
    have hh := hOther6 y hyRest
    omega
  subst y'
  obtain ⟨t,ht,r₁,hr₁,r₂,hr₂,hr₁u,hr₂u,hrne,hy1,hy2,ht1,ht2,ht9,ht6,htPure⟩ :=
    thirteen_ten_delta_five_deficient_mate_actual_four_cycle_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hw7
        hOther hDelta hz hzContact hu hwu huContact hy hy5 hOther6
  let T := K ∩ H
  let S := (T.erase w).erase y
  have hyT' : y ∈ T := hyT
  have hS3 : S.card = 3 := by
    have hyTw : y ∈ T.erase w := mem_erase.mpr ⟨(mem_erase.mp hy).1,hyT'⟩
    change ((T.erase w).erase y).card = 3
    rw [card_erase_of_mem hyTw,card_erase_of_mem hw]
    change (K ∩ H).card - 1 - 1 = 3
    omega
  have huOuter := (mem_erase.mp hu).2
  have huH := (mem_sdiff.mp (mem_erase.mp huOuter).2).1
  have huv := (mem_erase.mp huOuter).1
  have hWsplit := bare_grade_spoke_split (G := G) (H := H) w
  have hWone : (H.filter (Bare G w)).card ≤ 1 := by
    change bareContacts G H w ≤ 1
    omega
  have huF : u ∈ H.filter (Bare G w) := mem_filter.mpr ⟨huH,hwu⟩
  have hNoVW : ¬ Bare G v w := by
    intro hvw
    have hwv : Bare G w v := ⟨hvw.1.symm, fun ⟨q,hqw,hqv⟩ => hvw.2 ⟨q,hqv,hqw⟩⟩
    have hvF : v ∈ H.filter (Bare G w) := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,hwv⟩
    exact huv (card_le_one.mp hWone u huF v hvF)
  obtain ⟨_,hVcontacts,_⟩ := thirteen_ten_grade_nine_root_low_anchors_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 (mem_sdiff.mp hv).2 hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hSub : T.filter (Bare G v) ⊆ S := by
    intro q hq
    have hqT := (mem_filter.mp hq).1
    have hvq := (mem_filter.mp hq).2
    have hqw : q ≠ w := by intro he; subst q; exact hNoVW hvq
    have hqy : q ≠ y := by intro he; subst q; exact hNoVY hvq.1
    exact mem_erase.mpr ⟨hqy,mem_erase.mpr ⟨hqw,hqT⟩⟩
  have hFilterEq : T.filter (Bare G v) = S := by
    apply eq_of_subset_of_card_le hSub
    change S.card ≤ bareContacts G T v
    change bareContacts G T v = 3 at hVcontacts
    omega
  have hvt : Bare G v t := by
    have htF : t ∈ T.filter (Bare G v) := hFilterEq.symm ▸ ht
    exact (mem_filter.mp htF).2
  have htv : Bare G t v := ⟨hvt.1.symm, fun ⟨q,hqt,hqv⟩ => hvt.2 ⟨q,hqv,hqt⟩⟩
  have hr₁A : r₁ ∈ A := mem_filter.mpr ⟨mem_univ r₁,hy1⟩
  have hr₂A : r₂ ∈ A := mem_filter.mpr ⟨mem_univ r₂,hy2⟩
  have hr₁J := hRowsub (mem_inter.mpr ⟨hr₁A,(mem_sdiff.mp hr₁).1⟩)
  have hr₂J := hRowsub (mem_inter.mpr ⟨hr₂A,(mem_sdiff.mp hr₂).1⟩)
  have hvr₁ : v ≠ r₁ := by intro he; subst r₁; exact hNoVY hy1.1.symm
  have hvr₂ : v ≠ r₂ := by intro he; subst r₂; exact hNoVY hy2.1.symm
  have hty : t ≠ y := (mem_erase.mp ht).1
  exact thirteen_ten_raw_sixty_nine_cycle_root_retention_impossible_round4
    hG hNo14 hAlpha hJind hJ10 hyJ hyKeep hRawCap hty (mem_insert_self _ _)
      hr₁J hr₂J hvr₁ hvr₂ hrne htv ht1 ht2

#print axioms thirteen_ten_delta_five_low_private_root_low_grade_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
