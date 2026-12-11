import Order67ThirteenHighTenSelectedMateDeltaFiveRootFullSwapImpossibleRound4
import Order67ThirteenHighTenSelectedMateFiveSpokeTwoHighSuccessorRound4
/-! In the actual delta-five deficient-mate branch, the low-row private swap cannot add root plus a full column. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_low_private_root_full_column_impossible_round4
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
    (hp : p ∈ (((H \ K).erase v).erase z).erase u)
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
  have hpHout := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp).2).2).2
  have hpH := (mem_sdiff.mp hpHout).1
  have hpK := (mem_sdiff.mp hpHout).2
  have hpv : p ≠ v := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp).2).2).1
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
  have hAout (q : Fin 67) (hq : q ∈ A) : q ∉ K := by
    intro hqK
    have hyq := (mem_filter.mp hq).2
    exact hK (mem_inter.mp hyT).1 hqK hyq.1.ne hyq.1
  have hDisj : Disjoint J K := disjoint_left.mpr (by
    intro q hqJ hqK
    change q ∈ insert v (insert p (A.erase a)) at hqJ
    rcases mem_insert.mp hqJ with rfl | hqJ
    · exact (mem_sdiff.mp hv).2 hqK
    rcases mem_insert.mp hqJ with rfl | hqJ
    · exact hpK hqK
    · exact hAout q (mem_of_mem_erase hqJ) hqK)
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
  have hRawCap : (∑ q ∈ J, bareDegree G q) ≤ 70 := by
    change (∑ q ∈ insert v (insert p (A.erase a)), bareDegree G q) ≤ 70
    rw [sum_insert hvNot,sum_insert hpNot]
    have hv9 := hGrade v (mem_sdiff.mp hv).1
    have hp9 := hGrade p hpH
    omega
  exact thirteen_ten_delta_five_deficient_mate_root_full_column_swap_impossible_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hw7
      hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY hJind hJ10 hyJ hyKeep hRawCap
      hDisj hRowsub (mem_insert_self _ _) hp (mem_insert_of_mem (mem_insert_self _ _)) hpPrivate.1

#print axioms thirteen_ten_delta_five_low_private_root_full_column_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
