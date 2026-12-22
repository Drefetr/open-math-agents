import Order67ThirteenHighTenSelectedMateDeltaFivePrivateMateNoHighRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorMarkOrMateRound4
import Order67ThirteenHighTenSelectedMateSpokesFiveRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSuccessorSpecialHighRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveSelectedFullSuccessorRound4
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
theorem thirteen_ten_delta_five_deficient_mate_successor_must_insert_mark_round4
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
    (huDegree : 11 ≤ G.degree u)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32)
    (hHighLower : ∀ a ∈ bareRow G y ∩ H, 7 ≤ bareDegree G a) :
    ∃ t ∈ H, Bare G y t ∧ bareDegree G t ≤ 8 ∧ PureAt G y ∧
    ∃ a ∈ bareRow G y \ H, ∃ x ∈ H, ∃ q ∈ H,
      x ≠ v ∧ q ≠ v ∧ OrdinaryPrivateAt G (bareRow G y) a x ∧
      OrdinaryPrivateAt G (bareRow G y) a q ∧ x ≠ q ∧ ¬ G.Adj x q ∧
      8 ≤ bareDegree G x ∧ 8 ≤ bareDegree G q ∧
      ((x = w ∨ x = z) ∨ (q = w ∨ q = z)) ∧
      19 ≤ ∑ p ∈ ((bareRow G y).erase a) \ H, bareDegree G p ∧
      let J := insert x (insert q ((bareRow G y).erase a))
      G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧ y ∉ J ∧ v ∉ J ∧ u ∉ J ∧
      bareContacts G (J ∩ H) y = 4 ∧ bareContacts G (J \ H) y = 4 ∧
      (J ∩ H).card = 6 ∧ 69 ≤ (∑ p ∈ J, bareDegree G p) ∧
      (∑ p ∈ J, bareDegree G p) ≤ 70 ∧ bareContacts G J v ≤ 2 ∧
      ∃ s, (s = w ∨ s = z) ∧ s ∈ J ∧ bareDegree G s = 8 ∧
        spokes G H s = 7 ∧ PureAt G s := by
  obtain ⟨t,htH,hyt,ht8,hPure,a,ha,x,hxH,q,hqH,hxv,hqv,hx,hq,hxq,hMiss,hx8,hq8,hSpecial,hLow19,
      hJind,hJ10,hJlocal,hyJ,hvJ,hHigh4,hLow4,hJWidth,hRaw69,hRaw70,hVbound,hChosen⟩ :=
    thirteen_ten_delta_five_deficient_mate_successor_special_grade_eight_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade huDegree hy hy5 hNoVY hHighSum hHighLower
  let A := bareRow G y
  let J := insert x (insert q (A.erase a))
  have hyT := mem_of_mem_erase hy
  let T := K ∩ H
  let P := T.filter (Bare G u)
  have hwP : w ∈ P := by
    have huw : Bare G u w := ⟨hwu.1.symm,fun ⟨r,hru,hrw⟩ => hwu.2 ⟨r,hrw,hru⟩⟩
    exact mem_filter.mpr ⟨hw,huw⟩
  have huNotA : u ∉ A := by
    intro huA
    have hyu := (mem_filter.mp huA).2
    have huy : Bare G u y := ⟨hyu.1.symm,fun ⟨r,hru,hry⟩ => hyu.2 ⟨r,hry,hru⟩⟩
    have hyP : y ∈ P := mem_filter.mpr ⟨hyT,huy⟩
    have hh : 1 < P.card := one_lt_card.mpr ⟨w,hwP,y,hyP,(mem_erase.mp hy).1.symm⟩
    change P.card = 1 at huContact
    omega
  have huNotJ : u ∉ J := by
    intro huJ
    change u ∈ insert x (insert q (A.erase a)) at huJ
    rcases mem_insert.mp huJ with he | huJ
    · subst x
      have hu8 : bareDegree G u = 8 := by omega
      exact thirteen_ten_delta_five_private_mate_no_other_high_round4
        hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
          hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact hu8 huDegree hy hy5 hNoVY ha
          hx hqH hqv hxq hq hMiss
    rcases mem_insert.mp huJ with he | huJ
    · subst q
      have hu8 : bareDegree G u = 8 := by omega
      exact thirteen_ten_delta_five_private_mate_no_other_high_round4
        hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
          hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact hu8 huDegree hy hy5 hNoVY ha
          hq hxH hxv hxq.symm hx (fun h => hMiss h.symm)
    · exact huNotA (mem_of_mem_erase huJ)
  have hMarked : (x = w ∨ x = z) ∨ (q = w ∨ q = z) := by
    rcases hSpecial with hxSpecial | hqSpecial
    · rcases hxSpecial with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr h)
      · have hxJ : x ∈ J := mem_insert_self _ _
        exact False.elim (huNotJ (h ▸ hxJ))
    · rcases hqSpecial with h | h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
      · have hqJ : q ∈ J := mem_insert_of_mem (mem_insert_self _ _)
        exact False.elim (huNotJ (h ▸ hqJ))
  obtain ⟨s,hs,hSJ,hs8,_,hsMarked⟩ := hChosen
  have hsMark : s = w ∨ s = z := by
    rcases hs with h | h | h
    · exact Or.inl h
    · exact Or.inr h
    · exact False.elim (huNotJ (h ▸ hSJ))
  obtain ⟨hs7,hsPure⟩ := hsMarked hsMark
  exact ⟨t,htH,hyt,ht8,hPure,a,ha,x,hxH,q,hqH,hxv,hqv,hx,hq,hxq,hMiss,hx8,hq8,hMarked,hLow19,
    hJind,hJ10,hJlocal,hyJ,hvJ,huNotJ,hHigh4,hLow4,hJWidth,hRaw69,hRaw70,hVbound,
      s,hsMark,hSJ,hs8,hs7,hsPure⟩

#print axioms thirteen_ten_delta_five_deficient_mate_successor_must_insert_mark_round4
end
end Erdos151.Order67.ElevenHighThirteen