import Order67ThirteenHighTenSelectedMateRootSwapTwoContactRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveRootHighPrivatePairRound4
import Order67ThirteenHighTenSelectedMateFiveSpokeTwoHighSuccessorRound4
/-! The actual two-high private successor in the deficient-mate branch avoids the old root. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
open Erdos151.Order67.TwelveHighUpper (bare_row_card)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_delta_five_deficient_mate_successor_root_at_most_two_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y : Fin 67} (hv : v ∈ H \ K) (hv9 : bareDegree G v = 9) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ x ∈ K ∩ H, x ≠ w → bareDegree G x = 9)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 5)
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1) (huGrade : bareDegree G u ≤ 8)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y)
    (hHighSum : (∑ x ∈ bareRow G y ∩ H, bareDegree G x) ≤ 32)
    (hHighLower : ∀ a ∈ bareRow G y ∩ H, 7 ≤ bareDegree G a) :
    ∃ a ∈ bareRow G y \ H, ∃ x ∈ H, ∃ q ∈ H,
      x ≠ v ∧ q ≠ v ∧ OrdinaryPrivateAt G (bareRow G y) a x ∧
      OrdinaryPrivateAt G (bareRow G y) a q ∧ x ≠ q ∧ ¬ G.Adj x q ∧
      8 ≤ bareDegree G x ∧ 8 ≤ bareDegree G q ∧
      19 ≤ ∑ p ∈ ((bareRow G y).erase a) \ H, bareDegree G p ∧
      let J := insert x (insert q ((bareRow G y).erase a))
      G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧ y ∉ J ∧ v ∉ J ∧
      bareContacts G J y = 8 ∧ (J ∩ H).card = 6 ∧
      69 ≤ (∑ p ∈ J, bareDegree G p) ∧
      (∑ p ∈ J, bareDegree G p) ≤ 70 ∧ bareContacts G J v ≤ 2 := by
  have hy9 := hOther y (mem_of_mem_erase hy) (mem_erase.mp hy).1
  obtain ⟨a,ha,x,hxH,q,hqH,hx,hq,hxq,hMiss,hJind,hJ10,hx8,hq8,hLow19,hRaw69,hRaw70⟩ :=
    thirteen_ten_nine_five_row_32_two_high_successor_round4
      hG hNo14 hAlpha hLow hGrade hy9 hy5 hHighSum hHighLower
  have hxv : x ≠ v := by
    intro he
    subst x
    exact thirteen_ten_delta_five_low_private_root_high_impossible_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hw7
        hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY hHighSum ha hqH hxq.symm hx hq hMiss
  have hqv : q ≠ v := by
    intro he
    subst q
    have hVMiss : ¬ G.Adj v x := fun h => hMiss h.symm
    exact thirteen_ten_delta_five_low_private_root_high_impossible_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hw7
        hOther hDelta hz hzContact hu hwu huContact huGrade hy hy5 hNoVY hHighSum ha hxH hxq hq hx hVMiss
  let A := bareRow G y
  let J := insert x (insert q (A.erase a))
  have hA9 : A.card = 9 := (bare_row_card y).trans hy9
  have haA : a ∈ A := (mem_sdiff.mp ha).1
  have hRet : A.erase a ⊆ J := by
    intro r hr
    exact mem_insert_of_mem (mem_insert_of_mem hr)
  have hRet8 : (A.erase a).card = 8 := by rw [card_erase_of_mem haA,hA9]
  have hyJ : y ∉ J := by
    intro hyJ
    obtain ⟨r,hr⟩ := card_pos.mp (by omega : 0 < (A.erase a).card)
    have hrJ := hRet hr
    have hyr := (mem_filter.mp (mem_of_mem_erase hr)).2
    exact hJind hyJ hrJ hyr.1.ne hyr.1
  have hvA : v ∉ A := by
    intro hvA
    exact hNoVY (mem_filter.mp hvA).2.1.symm
  have hvJ : v ∉ J := by
    intro hvJ
    change v ∈ insert x (insert q (A.erase a)) at hvJ
    rcases mem_insert.mp hvJ with he | hvJ
    · exact hxv he.symm
    rcases mem_insert.mp hvJ with he | hvJ
    · exact hqv he.symm
    · exact hvA (mem_of_mem_erase hvJ)
  have hyKeep : 8 ≤ bareContacts G J y := by
    have hsub : A.erase a ⊆ J.filter (Bare G y) := by
      intro r hr
      exact mem_filter.mpr ⟨hRet hr,(mem_filter.mp (mem_of_mem_erase hr)).2⟩
    have hh := card_le_card hsub
    change (A.erase a).card ≤ bareContacts G J y at hh
    omega
  have hLocal := ordinary_local_of_maximum_independent hJind (hJ10.trans hAlpha.symm)
  obtain ⟨hSelected,hUniqueLow⟩ := thirteen_ten_grade_nine_root_high_neighbors_selected_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 (mem_sdiff.mp hv).2 hv9 hv6 hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hAout (r : Fin 67) (hr : r ∈ A) : r ∉ K := by
    intro hrK
    have hyr := (mem_filter.mp hr).2
    exact hK (mem_inter.mp (mem_of_mem_erase hy)).1 hrK hyr.1.ne hyr.1
  have hNoBoth : ¬ (G.Adj v x ∧ G.Adj v q) := by
    rintro ⟨hvx,hvq⟩
    exact thirteen_ten_delta_five_deficient_root_cannot_see_two_private_highs_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv9 hv6 hWidth hKeep hKeep8
        hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY ha
        hxH hqH hxq hx hq hvx hvq
  have hVbound := thirteen_ten_root_private_swap_two_contact_cap_round4
    (a := a) hxq hSelected hUniqueLow hAout hNoBoth
  change bareContacts G J v ≤ 2 at hVbound
  have hxNotBare : ¬ Bare G y x := by
    intro h
    exact hx.1 (mem_filter.mpr ⟨mem_univ x,h⟩)
  have hqNotBare : ¬ Bare G y q := by
    intro h
    exact hq.1 (mem_filter.mpr ⟨mem_univ q,h⟩)
  have hBase : (A.erase a).filter (Bare G y) = A.erase a := by
    apply filter_eq_self.mpr
    intro r hr
    exact (mem_filter.mp (mem_of_mem_erase hr)).2
  have hFilter : J.filter (Bare G y) = A.erase a := by
    change (insert x (insert q (A.erase a))).filter (Bare G y) = A.erase a
    simp [filter_insert,hxNotBare,hqNotBare,hBase]
  have hyExact : bareContacts G J y = 8 := by
    change (J.filter (Bare G y)).card = 8
    rw [hFilter,hRet8]
  have hAHigh : (A ∩ H).card = 4 := by
    have hh := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
    change (A ∩ H).card + spokes G H y = bareDegree G y at hh
    omega
  have hJHigh : J ∩ H = insert x (insert q (A ∩ H)) := by
    ext r
    constructor
    · intro hr
      have hrJ := (mem_inter.mp hr).1
      have hrH := (mem_inter.mp hr).2
      change r ∈ insert x (insert q (A.erase a)) at hrJ
      rcases mem_insert.mp hrJ with rfl | hrJ
      · exact mem_insert_self _ _
      rcases mem_insert.mp hrJ with rfl | hrJ
      · exact mem_insert_of_mem (mem_insert_self _ _)
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_inter.mpr ⟨mem_of_mem_erase hrJ,hrH⟩))
    · intro hr
      rcases mem_insert.mp hr with rfl | hr
      · exact mem_inter.mpr ⟨mem_insert_self _ _,hxH⟩
      rcases mem_insert.mp hr with rfl | hr
      · exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_self _ _),hqH⟩
      · have hrA := (mem_inter.mp hr).1
        have hrH := (mem_inter.mp hr).2
        have hne : r ≠ a := by intro he; subst r; exact (mem_sdiff.mp ha).2 hrH
        exact mem_inter.mpr ⟨mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr ⟨hne,hrA⟩)),hrH⟩
  have hqNotHigh : q ∉ A ∩ H := fun h => hq.1 (mem_inter.mp h).1
  have hxNotHigh : x ∉ insert q (A ∩ H) := by
    intro h
    rcases mem_insert.mp h with he | he
    · exact hxq he
    · exact hx.1 (mem_inter.mp he).1
  have hJWidth : (J ∩ H).card = 6 := by
    rw [hJHigh,card_insert_of_notMem hxNotHigh,card_insert_of_notMem hqNotHigh,hAHigh]
  exact ⟨a,ha,x,hxH,q,hqH,hxv,hqv,hx,hq,hxq,hMiss,hx8,hq8,hLow19,
    hJind,hJ10,hLocal,hyJ,hvJ,hyExact,hJWidth,hRaw69,hRaw70,hVbound⟩

#print axioms thirteen_ten_delta_five_deficient_mate_successor_root_at_most_two_round4
end
end Erdos151.Order67.ElevenHighThirteen
