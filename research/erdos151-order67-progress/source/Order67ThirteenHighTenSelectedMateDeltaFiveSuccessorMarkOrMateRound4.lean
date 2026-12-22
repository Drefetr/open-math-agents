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
theorem thirteen_ten_delta_five_deficient_mate_successor_mark_or_mate_round4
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
      ((x = w ∨ x = z ∨ x = u) ∨ (q = w ∨ q = z ∨ q = u)) ∧
      19 ≤ ∑ p ∈ ((bareRow G y).erase a) \ H, bareDegree G p ∧
      let J := insert x (insert q ((bareRow G y).erase a))
      G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧ y ∉ J ∧ v ∉ J ∧
      bareContacts G (J ∩ H) y = 4 ∧ bareContacts G (J \ H) y = 4 ∧
      (J ∩ H).card = 6 ∧ 69 ≤ (∑ p ∈ J, bareDegree G p) ∧
      (∑ p ∈ J, bareDegree G p) ≤ 70 ∧ bareContacts G J v ≤ 2 := by
  obtain ⟨t,htH,hyt,ht8,hPure,a,ha,x,hxH,q,hqH,hxv,hqv,hx,hq,hxq,hMiss,hx8,hq8,hSpecial,hLow19,
      hJind,hJ10,hJlocal,hyJ,hvJ,hHigh4,hLow4,hJWidth,hRaw69,hRaw70,hVbound⟩ :=
    thirteen_ten_delta_five_deficient_mate_successor_special_high_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY hHighSum hHighLower
  let A := bareRow G y
  let J := insert x (insert q (A.erase a))
  let S := ((K ∩ H).erase w).erase y
  let R := A ∩ H
  have hyT := mem_of_mem_erase hy
  have hy9 := hOther y hyT (mem_erase.mp hy).1
  have hA9 : A.card = 9 := (Erdos151.Order67.TwelveHighUpper.bare_row_card y).trans hy9
  have haA : a ∈ A := (mem_sdiff.mp ha).1
  have haLow : a ∉ H := (mem_sdiff.mp ha).2
  have hyNoPrivate : ¬ OrdinaryPrivateAt G A a y := by
    intro hyPrivate
    obtain ⟨r,hr⟩ := card_pos.mp (by rw [card_erase_of_mem haA,hA9]; decide : 0 < (A.erase a).card)
    have hrA := mem_of_mem_erase hr
    have hra := (mem_erase.mp hr).1
    exact hyPrivate.2.2 r hrA hra (mem_filter.mp hrA).2.1
  have hAout (r : Fin 67) (hr : r ∈ A) : r ∉ K := by
    intro hrK
    have hyr := (mem_filter.mp hr).2
    exact hK (mem_inter.mp hyT).1 hrK hyr.1.ne hyr.1
  have hRowsub : R ⊆ J := by
    intro r hr
    have hrA := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hra : r ≠ a := by intro he; subst r; exact haLow hrH
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hra,hrA⟩))
  have hRet8 : (A.erase a).card = 8 := by rw [card_erase_of_mem haA,hA9]
  have hyKeep : 8 ≤ bareContacts G J y := by
    have hSub : A.erase a ⊆ J.filter (Bare G y) := by
      intro r hr
      exact mem_filter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem hr),
        (mem_filter.mp (mem_of_mem_erase hr)).2⟩
    have hh := card_le_card hSub
    change (A.erase a).card ≤ bareContacts G J y at hh
    omega
  obtain ⟨hS3,hR4,hRcross,hCap⟩ := thirteen_ten_delta_five_deficient_root_miss_four_columns_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
      hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY
  have hInS (p : Fin 67) (hpH : p ∈ H) (hpK : p ∈ K) (hpw : p ≠ w)
      (hpPrivate : OrdinaryPrivateAt G A a p) : p ∈ S := by
    have hpy : p ≠ y := by intro he; subst p; exact hyNoPrivate hpPrivate
    exact mem_erase.mpr ⟨hpy,mem_erase.mpr ⟨hpw,mem_inter.mpr ⟨hpK,hpH⟩⟩⟩
  have hFull (p : Fin 67) (hpH : p ∈ H) (hpK : p ∉ K) (hpv : p ≠ v)
      (hpz : p ≠ z) (hpu : p ≠ u) : p ∈ (((H \ K).erase v).erase z).erase u :=
    mem_erase.mpr ⟨hpu,mem_erase.mpr ⟨hpz,mem_erase.mpr ⟨hpv,mem_sdiff.mpr ⟨hpH,hpK⟩⟩⟩⟩
  have hMissR (p : Fin 67) (hpPrivate : OrdinaryPrivateAt G A a p) :
      ∀ r ∈ R, ¬ G.Adj p r := by
    intro r hr
    have hrA := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hra : r ≠ a := by intro he; subst r; exact haLow hrH
    exact hpPrivate.2.2 r hrA hra
  have hMixed (p s : Fin 67) (hpS : p ∈ S) (hpPrivate : OrdinaryPrivateAt G A a p)
      (hpJ : p ∈ J) (hsFull : s ∈ (((H \ K).erase v).erase z).erase u)
      (hsJ : s ∈ J) (hsNotRow : s ∉ A)
      (hOnly : ∀ r ∈ J, r ∈ K → r = p) : False := by
    have hSout : S.erase p ⊆ univ \ J := by
      intro r hr
      have hrS := mem_of_mem_erase hr
      have hrT := mem_of_mem_erase (mem_of_mem_erase hrS)
      have hrK := (mem_inter.mp hrT).1
      have hrp := (mem_erase.mp hr).1
      exact mem_sdiff.mpr ⟨mem_univ r,fun hrJ => hrp (hOnly r hrJ hrK)⟩
    exact thirteen_ten_delta_five_selected_full_successor_impossible_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY
        hJind hJ10 hyJ hyKeep hRaw70 ha hpS hpPrivate hpJ hsFull hsJ hsNotRow hRowsub hSout
  have hStrong : (x = w ∨ x = z ∨ x = u) ∨ (q = w ∨ q = z ∨ q = u) := by
    by_contra hn
    have hxw : x ≠ w := fun h => hn (Or.inl (Or.inl h))
    have hxz : x ≠ z := fun h => hn (Or.inl (Or.inr (Or.inl h)))
    have hxu : x ≠ u := fun h => hn (Or.inl (Or.inr (Or.inr h)))
    have hqw : q ≠ w := fun h => hn (Or.inr (Or.inl h))
    have hqz : q ≠ z := fun h => hn (Or.inr (Or.inr (Or.inl h)))
    have hqu : q ≠ u := fun h => hn (Or.inr (Or.inr (Or.inr h)))
    by_cases hxK : x ∈ K
    · have hxS := hInS x hxH hxK hxw hx
      by_cases hqK : q ∈ K
      · have hqS := hInS q hqH hqK hqw hq
        exact thirteen_ten_four_columns_two_missed_three_selected_impossible_round4
          hS3 hR4 inter_subset_right hxS hqS hxq hRcross (fun p hp => (hCap p hp).le)
            (hMissR x hx) (hMissR q hq)
      · have hqFull := hFull q hqH hqK hqv hqz hqu
        have hOnly : ∀ r ∈ J, r ∈ K → r = x := by
          intro r hrJ hrK
          change r ∈ insert x (insert q (A.erase a)) at hrJ
          rcases mem_insert.mp hrJ with he | hrJ
          · exact he
          rcases mem_insert.mp hrJ with he | hrJ
          · subst r; exact False.elim (hqK hrK)
          · exact False.elim (hAout r (mem_of_mem_erase hrJ) hrK)
        exact hMixed x q hxS hx (mem_insert_self _ _) hqFull
          (mem_insert_of_mem (mem_insert_self _ _)) hq.1 hOnly
    · have hqK : q ∈ K := by
        rcases hSpecial with hxSpec | hqSpec
        · rcases hxSpec with h | h | h
          · exact False.elim (hxK h)
          · exact False.elim (hxz h)
          · exact False.elim (hxu h)
        · rcases hqSpec with h | h | h
          · exact h
          · exact False.elim (hqz h)
          · exact False.elim (hqu h)
      have hqS := hInS q hqH hqK hqw hq
      have hxFull := hFull x hxH hxK hxv hxz hxu
      have hOnly : ∀ r ∈ J, r ∈ K → r = q := by
        intro r hrJ hrK
        change r ∈ insert x (insert q (A.erase a)) at hrJ
        rcases mem_insert.mp hrJ with he | hrJ
        · subst r; exact False.elim (hxK hrK)
        rcases mem_insert.mp hrJ with he | hrJ
        · exact he
        · exact False.elim (hAout r (mem_of_mem_erase hrJ) hrK)
      exact hMixed q x hqS hq (mem_insert_of_mem (mem_insert_self _ _)) hxFull
        (mem_insert_self _ _) hx.1 hOnly
  exact ⟨t,htH,hyt,ht8,hPure,a,ha,x,hxH,q,hqH,hxv,hqv,hx,hq,hxq,hMiss,hx8,hq8,hStrong,hLow19,
    hJind,hJ10,hJlocal,hyJ,hvJ,hHigh4,hLow4,hJWidth,hRaw69,hRaw70,hVbound⟩

#print axioms thirteen_ten_delta_five_deficient_mate_successor_mark_or_mate_round4
end
end Erdos151.Order67.ElevenHighThirteen