import Order67ThirteenHighTenSelectedMateDeltaFiveTwoFullSuccessorRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorRootTwoRound4
import Order67ThirteenHighTenSelectedMateFiveSpokeSuccessorFourFourRound4
import Order67ThirteenHighTenSelectedMateFiveSpokeRow32PureRound4
/-! The actual two-high successor must use an old selected high or one of the two exceptional highs. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_deficient_mate_successor_special_high_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1) (huGrade : bareDegree G u ≤ 8)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32)
    (hHighLower : ∀ a ∈ bareRow G y ∩ H, 7 ≤ bareDegree G a) :
    ∃ t ∈ H, Bare G y t ∧ bareDegree G t ≤ 8 ∧ PureAt G y ∧
    ∃ a ∈ bareRow G y \ H, ∃ x ∈ H, ∃ q ∈ H,
      x ≠ v ∧ q ≠ v ∧ OrdinaryPrivateAt G (bareRow G y) a x ∧
      OrdinaryPrivateAt G (bareRow G y) a q ∧ x ≠ q ∧ ¬ G.Adj x q ∧
      8 ≤ bareDegree G x ∧ 8 ≤ bareDegree G q ∧
      ((x ∈ K ∨ x = z ∨ x = u) ∨ (q ∈ K ∨ q = z ∨ q = u)) ∧
      19 ≤ ∑ p ∈ ((bareRow G y).erase a) \ H, bareDegree G p ∧
      let J := insert x (insert q ((bareRow G y).erase a))
      G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧ y ∉ J ∧ v ∉ J ∧
      bareContacts G (J ∩ H) y = 4 ∧ bareContacts G (J \ H) y = 4 ∧
      (J ∩ H).card = 6 ∧ 69 ≤ (∑ p ∈ J, bareDegree G p) ∧
      (∑ p ∈ J, bareDegree G p) ≤ 70 ∧ bareContacts G J v ≤ 2 := by
  have hyT := mem_of_mem_erase hy
  have hy9 := hOther y hyT (mem_erase.mp hy).1
  obtain ⟨t,htH,hyt,ht8,hPure⟩ := thirteen_ten_nine_five_row_32_actual_mate_pure_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes (mem_inter.mp hyT).2 hy9 hy5 hHighSum
  obtain ⟨a,ha,x,hxH,q,hqH,hxv,hqv,hx,hq,hxq,hMiss,hx8,hq8,hLow19,
      hJind,hJ10,hJlocal,hyJ,hvJ,hyExact,hJWidth,hRaw69,hRaw70,hVbound⟩ :=
    thirteen_ten_delta_five_deficient_mate_successor_root_at_most_two_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY hHighSum hHighLower
  let A := bareRow G y
  let J := insert x (insert q (A.erase a))
  have hAout (r : Fin 67) (hr : r ∈ A) : r ∉ K := by
    intro hrK
    have hyr := (mem_filter.mp hr).2
    exact hK (mem_inter.mp hyT).1 hrK hyr.1.ne hyr.1
  have hRowsub : A ∩ H ⊆ J := by
    intro r hr
    have hrA := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hra : r ≠ a := by intro he; subst r; exact (mem_sdiff.mp ha).2 hrH
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hra,hrA⟩))
  have hSpecial : (x ∈ K ∨ x = z ∨ x = u) ∨ (q ∈ K ∨ q = z ∨ q = u) := by
    by_contra hn
    have hxNo : ¬ (x ∈ K ∨ x = z ∨ x = u) := fun h => hn (Or.inl h)
    have hqNo : ¬ (q ∈ K ∨ q = z ∨ q = u) := fun h => hn (Or.inr h)
    have hxK : x ∉ K := fun h => hxNo (Or.inl h)
    have hqK : q ∉ K := fun h => hqNo (Or.inl h)
    have hxz : x ≠ z := fun h => hxNo (Or.inr (Or.inl h))
    have hqz : q ≠ z := fun h => hqNo (Or.inr (Or.inl h))
    have hxu : x ≠ u := fun h => hxNo (Or.inr (Or.inr h))
    have hqu : q ≠ u := fun h => hqNo (Or.inr (Or.inr h))
    have hxFull : x ∈ (((H \ K).erase v).erase z).erase u :=
      mem_erase.mpr ⟨hxu,mem_erase.mpr ⟨hxz,mem_erase.mpr ⟨hxv,mem_sdiff.mpr ⟨hxH,hxK⟩⟩⟩⟩
    have hqFull : q ∈ (((H \ K).erase v).erase z).erase u :=
      mem_erase.mpr ⟨hqu,mem_erase.mpr ⟨hqz,mem_erase.mpr ⟨hqv,mem_sdiff.mpr ⟨hqH,hqK⟩⟩⟩⟩
    have hDisj : Disjoint J K := disjoint_left.mpr (by
      intro r hrJ hrK
      change r ∈ insert x (insert q (A.erase a)) at hrJ
      rcases mem_insert.mp hrJ with rfl | hrJ
      · exact hxK hrK
      rcases mem_insert.mp hrJ with rfl | hrJ
      · exact hqK hrK
      · exact hAout r (mem_of_mem_erase hrJ) hrK)
    exact thirteen_ten_delta_five_two_full_columns_successor_impossible_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hw7
        hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY hJind hJ10 hyJ (by omega) hRaw70
        hDisj hRowsub hxFull hqFull (mem_insert_self _ _) (mem_insert_of_mem (mem_insert_self _ _)) hxq hx.1 hq.1
  have hFourFour := thirteen_ten_nine_five_low_drop_contacts_four_four_round4 hy9 hy5 ha hx.1 hq.1
  exact ⟨t,htH,hyt,ht8,hPure,a,ha,x,hxH,q,hqH,hxv,hqv,hx,hq,hxq,hMiss,hx8,hq8,hSpecial,hLow19,
    hJind,hJ10,hJlocal,hyJ,hvJ,hFourFour.1,hFourFour.2,hJWidth,hRaw69,hRaw70,hVbound⟩

#print axioms thirteen_ten_delta_five_deficient_mate_successor_special_high_round4
end
end Erdos151.Order67.ElevenHighThirteen
