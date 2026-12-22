import Order67PEmptyLowPuritySuccessors
import Order67ThirteenHighTenSelectedMateSuccessorRawSixtyNineRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveRootSevenSuccessorRound4
/-! The omitted pure mark has one or two old-low contacts; a unique contact gives a real width-six swap. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open ThirteenHighThirteen (raw_sum_ge_floor_add_center_excess)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {v w z : Fin 67}
open Classical in
theorem thirteen_ten_omitted_pure_mark_old_low_swap_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    (hK : G.IsIndepSet K) (hK10 : K.card = 10) (hWidth : (K ∩ H).card = 5)
    (hvK : v ∉ K) (hKeep8 : 8 ≤ bareContacts G K v)
    (hw : w ∈ K ∩ H) (hw8 : bareDegree G w = 8)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hzH : z ∈ H) (hzK : z ∉ K) (hzv : z ≠ v)
    (hz8 : bareDegree G z = 8) (hzPure : PureAt G z)
    (hzHigh0 : bareContacts G (K ∩ H) z = 0) :
    1 ≤ bareContacts G (K \ H) z ∧ bareContacts G (K \ H) z ≤ 2 ∧
    (bareContacts G (K \ H) z = 1 →
      ∃ b ∈ K \ H, Bare G z b ∧ OrdinaryPrivateAt G K b z ∧
        (∀ r, OrdinaryPrivateAt G K b r → r = z) ∧
        let J := insert z (K.erase b)
        G.IsIndepSet J ∧ J.card = 10 ∧ OrdinaryLocal G J ∧
        (J ∩ H).card = 6 ∧ 7 ≤ bareContacts G J v ∧
        (∑ t ∈ J, bareDegree G t) = 72) := by
  let T := K ∩ H
  let L := K \ H
  change bareContacts G T z = 0 at hzHigh0
  have hT5 : T.card = 5 := hWidth
  have hL5 : L.card = 5 := by
    have hh := card_sdiff_add_card_inter K H
    change L.card + T.card = K.card at hh
    omega
  have hOtherSum : (∑ t ∈ T.erase w, bareDegree G t) = 36 := by
    calc
      _ = ∑ _t ∈ T.erase w, (9 : Nat) := by
        apply sum_congr rfl
        intro t ht
        exact hOther t (mem_of_mem_erase ht) (mem_erase.mp ht).1
      _ = 36 := by rw [sum_const,smul_eq_mul,card_erase_of_mem hw,hT5]
  have hHigh44 : (∑ t ∈ T, bareDegree G t) = 44 := by
    have hh := sum_erase_add T (fun t => bareDegree G t) hw
    omega
  have hLowUpper : (∑ t ∈ L, bareDegree G t) ≤ 25 := by
    have hh := sum_le_sum (s := L) (fun t ht => hLow t (mem_sdiff.mp ht).2)
    simpa [hL5] using hh
  have hPart := sum_sdiff (f := bareDegree G) (show T ⊆ K from inter_subset_left)
  have hPart' : (∑ t ∈ L, bareDegree G t) + (∑ t ∈ T, bareDegree G t) =
      ∑ t ∈ K, bareDegree G t := by
    simpa [T,L,sdiff_inter_self_left] using hPart
  have hRawUpper : (∑ t ∈ K, bareDegree G t) ≤ 69 := by omega
  have hLocal := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  have hFloor := effective_floor_at_local_ten hG hNo14 hK hLocal hK10
  have hRawLower := raw_sum_ge_floor_add_center_excess hK hvK hFloor
  change 63 + (bareContacts G K v - 2) ≤ ∑ t ∈ K, bareDegree G t at hRawLower
  have hRaw69 : (∑ t ∈ K, bareDegree G t) = 69 := by omega
  have hLow25 : (∑ t ∈ L, bareDegree G t) = 25 := by omega
  have hLowEach (t : Fin 67) (ht : t ∈ L) : bareDegree G t = 5 := by
    have hEq : (∑ t ∈ L, bareDegree G t) = ∑ _t ∈ L, (5 : Nat) := by simp [hLow25,hL5]
    exact (sum_eq_sum_iff_of_le (fun t ht => hLow t (mem_sdiff.mp ht).2)).mp hEq t ht
  have hNoEx := thirteen_ten_raw_sixty_nine_zero_other_excess_round4
    hG hNo14 hAlpha hK hK10 hvK hKeep8 hRawUpper
  have hzUpper := hNoEx z hzK hzv
  have hPartition := bareContacts_partition (G := G) (I := K) (H := H) z
  have hzLowUpper : bareContacts G L z ≤ 2 := by
    change bareContacts G L z + bareContacts G T z = bareContacts G K z at hPartition
    omega
  obtain ⟨b,hbK,hzbAdj⟩ := hLocal.1 z hzK
  have hzb := hzPure b hzbAdj
  have hbH : b ∉ H := by
    intro hbH
    have hh : 0 < bareContacts G T z := card_pos.mpr ⟨b,mem_filter.mpr ⟨mem_inter.mpr ⟨hbK,hbH⟩,hzb⟩⟩
    omega
  have hbL : b ∈ L := mem_sdiff.mpr ⟨hbK,hbH⟩
  have hzLowPos : 1 ≤ bareContacts G L z :=
    card_pos.mpr ⟨b,mem_filter.mpr ⟨hbL,hzb⟩⟩
  refine ⟨hzLowPos,hzLowUpper,?_⟩
  intro hzLow1
  have hOne : (L.filter (Bare G z)).card = 1 := hzLow1
  obtain ⟨a,ha⟩ := card_eq_one.mp hOne
  have hbFilter : b ∈ L.filter (Bare G z) := mem_filter.mpr ⟨hbL,hzb⟩
  have hba : b = a := by rw [ha] at hbFilter; exact mem_singleton.mp hbFilter
  have hPriv : OrdinaryPrivateAt G K b z := by
    refine ⟨hzK,hzbAdj,?_⟩
    intro t htK htb hzt
    have hztBare := hzPure t hzt
    have htNotH : t ∉ H := by
      intro htH
      have hh : 0 < bareContacts G T z := card_pos.mpr ⟨t,mem_filter.mpr ⟨mem_inter.mpr ⟨htK,htH⟩,hztBare⟩⟩
      omega
    have htFilter : t ∈ L.filter (Bare G z) := mem_filter.mpr ⟨mem_sdiff.mpr ⟨htK,htNotH⟩,hztBare⟩
    rw [ha] at htFilter
    exact htb ((mem_singleton.mp htFilter).trans hba.symm)
  have hUnique (r : Fin 67) (hr : OrdinaryPrivateAt G K b r) : r = z := by
    by_contra hrz
    have hzr := hLocal.2 b hbK z r hPriv hr (Ne.symm hrz)
    exact hzb.2 ⟨r,hzr.symm,hr.2.1⟩
  let J := insert z (K.erase b)
  have hSwap := Erdos151.Order67.AtMostFiveHigh.swap_one hK hbK hPriv
  have hJ : G.IsIndepSet J := hSwap.1
  have hJ10 : J.card = 10 := by change (insert z (K.erase b)).card = 10; omega
  have hJlocal := ordinary_local_of_maximum_independent hJ (hJ10.trans hAlpha.symm)
  have hzT : z ∉ T := fun ht => hzK (mem_inter.mp ht).1
  have hJHigh : J ∩ H = insert z T := by
    ext t
    simp only [J,T,mem_inter,mem_insert,mem_erase]
    constructor
    · rintro ⟨ht | ⟨htb,htK⟩,htH⟩
      · exact Or.inl ht
      · exact Or.inr ⟨htK,htH⟩
    · rintro (rfl | ⟨htK,htH⟩)
      · exact ⟨Or.inl rfl,hzH⟩
      · have htb : t ≠ b := fun he => hbH (he ▸ htH)
        exact ⟨Or.inr ⟨htb,htK⟩,htH⟩
  have hJ6 : (J ∩ H).card = 6 := by rw [hJHigh,card_insert_of_notMem hzT,hT5]
  have hRet : K.erase b ⊆ J := subset_insert _ _
  have hOldContact := card_le_card (filter_subset_filter (Bare G v) hRet)
  have hEraseContact : bareContacts G (K.erase b) v + 1 ≥ bareContacts G K v := by
    have hsub : K.filter (Bare G v) ⊆ insert b ((K.erase b).filter (Bare G v)) := by
      intro t ht
      by_cases he : t = b
      · exact mem_insert.mpr (Or.inl he)
      · exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_erase.mpr ⟨he,(mem_filter.mp ht).1⟩,(mem_filter.mp ht).2⟩))
    have hh := card_le_card hsub
    have hc := card_insert_le b ((K.erase b).filter (Bare G v))
    change bareContacts G K v ≤ (insert b ((K.erase b).filter (Bare G v))).card at hh
    change (insert b ((K.erase b).filter (Bare G v))).card ≤ bareContacts G (K.erase b) v + 1 at hc
    omega
  change bareContacts G (K.erase b) v ≤ bareContacts G J v at hOldContact
  have hJraw : (∑ t ∈ J, bareDegree G t) = 72 := by
    have hErase := sum_erase_add K (fun t => bareDegree G t) hbK
    have hzErase : z ∉ K.erase b := fun hz => hzK (mem_of_mem_erase hz)
    change (∑ t ∈ insert z (K.erase b), bareDegree G t) = 72
    rw [sum_insert hzErase]
    have hb5 := hLowEach b hbL
    omega
  exact ⟨b,hbL,hzb,hPriv,hUnique,hJ,hJ10,hJlocal,hJ6,by change 7 ≤ bareContacts G J v; omega,hJraw⟩
#print axioms thirteen_ten_omitted_pure_mark_old_low_swap_round4
end
end Erdos151.Order67.ElevenHighThirteen
