import Order67ThirteenHighTwelveNoEightSixASixHighNeighbors
import Order67ThirteenHighTwelveNoEightNineSevenTerminalFourALowExclusive
import Order67ThirteenHighTwelveNoEightCrossingCounts

/-! Six seven-spoke highs leave six independent three-neighbour highs and their common hub. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open RankTwelveCrossing (flipBare)

open Classical in
theorem rank_twelve_no_eight_all_nine_six_a_highs
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hA6 : (H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)).card = 6) :
    let A := H.filter (fun v => bareDegree G v = 9 ∧ spokes G H v = 7)
    let D := sixAHighNeighbors G H
    ∃ w ∈ H, w ∉ A ∪ D ∧ H.erase w = A ∪ D ∧ D.card = 6 ∧ spokes G H w = 3 ∧
      (∀ d ∈ D, spokes G H d = 6 ∧ Bare G d w ∧ bareContacts G A d = 2 ∧
        ∃ e ∈ D, e ≠ d ∧ H.filter (Bare G e) = H.filter (Bare G d)) ∧
      (∀ a ∈ A, bareContacts G D a = 2) ∧ (∀ x ∈ H.erase w, bareContacts G (H.erase w) x = 2) := by
  intro A D
  change A.card = 6 at hA6
  obtain ⟨hD6, hDType⟩ := rank_twelve_no_eight_six_a_six_high_neighbors ctx hH hAlpha hSp hA6
  change D.card = 6 at hD6
  change ∀ z ∈ D, bareDegree G z = 9 ∧ spokes G H z = 6 at hDType
  have hAH : A ⊆ H := filter_subset _ _
  have hDH : D ⊆ H := filter_subset _ _
  have hAD : Disjoint A D := disjoint_left.mpr fun x hx hd => by
    have hx7 := (mem_filter.mp hx).2.2
    have hx6 := (hDType x hd).2
    omega
  have hSize : (A ∪ D).card = 12 := by rw [card_union_of_disjoint hAD, hA6, hD6]
  have hUnion := union_subset hAH hDH
  obtain ⟨w, hw⟩ := card_pos.mp (show 0 < (H \ (A ∪ D)).card from by rw [card_sdiff_of_subset hUnion, hH, hSize]; decide)
  obtain ⟨hwH, hwOut⟩ := mem_sdiff.mp hw
  have hP : H.erase w = A ∪ D := by
    symm
    apply eq_of_subset_of_card_le
    · intro v hv
      exact mem_erase.mpr ⟨fun e => hwOut (e ▸ hv), hUnion hv⟩
    · rw [hSize, card_erase_of_mem hwH, hH]
  have hADRows (a : Fin 67) (ha : a ∈ A) : H.filter (Bare G a) ⊆ D := by
    intro x hx
    obtain ⟨hxH, hax⟩ := mem_filter.mp hx
    refine mem_filter.mpr ⟨hxH, card_pos.mpr ⟨a, ?_⟩⟩
    exact mem_filter.mpr ⟨ha, flipBare hax⟩
  have hARow (a : Fin 67) (ha : a ∈ A) : (H.filter (Bare G a)).card = 2 := by
    have hc := (bare_row_cut (G := G) (H := H) a).1
    rw [(bare_row_cut (G := G) (H := H) a).2] at hc
    have haType := (mem_filter.mp ha).2
    change bareContacts G H a = 2
    omega
  have hDRow (d : Fin 67) (hd : d ∈ D) : (H.filter (Bare G d)).card = 3 := by
    have hc := (bare_row_cut (G := G) (H := H) d).1
    rw [(bare_row_cut (G := G) (H := H) d).2] at hc
    have hdType := hDType d hd
    change bareContacts G H d = 3
    omega
  have hDContact (d : Fin 67) (hd : d ∈ D) : bareContacts G A d = 2 := by
    obtain ⟨a, ha⟩ := card_pos.mp (mem_filter.mp hd).2
    obtain ⟨haA, hda⟩ := mem_filter.mp ha
    obtain ⟨haH, ha9, ha7⟩ := mem_filter.mp haA
    exact rank_twelve_no_eight_six_a_high_contact_exactly_two ctx hH hAlpha hSp hA6 haH ha9 ha7
      (hDH hd) (flipBare hda)
  have hTwinRow (d : Fin 67) (hd : d ∈ D) : ∃ e ∈ D, e ≠ d ∧
      A.filter (Bare G d) = A.filter (Bare G e) ∧ (∀ q ∈ D, ¬ Bare G d q) := by
    obtain ⟨a, ha⟩ := card_pos.mp (mem_filter.mp hd).2
    obtain ⟨haA, hda⟩ := mem_filter.mp ha
    obtain ⟨haH, ha9, ha7⟩ := mem_filter.mp haA
    obtain ⟨b, hbH, hba, hb9, hb7, hSame⟩ := rank_twelve_no_eight_six_a_has_twin ctx hH hAlpha hSp hA6 haH ha9 ha7
    have hbA : b ∈ A := mem_filter.mpr ⟨hbH, hb9, hb7⟩
    have hSame' : H.filter (Bare G b) = H.filter (Bare G a) := by
      simpa only [ManyHigh.bareRow, filter_inter, univ_inter] using hSame
    let X := H.filter (Bare G a)
    have hdX : d ∈ X := mem_filter.mpr ⟨hDH hd, flipBare hda⟩
    have hX2 := hARow a haA
    obtain ⟨e, he⟩ := card_pos.mp (show 0 < (X.erase d).card from by rw [card_erase_of_mem hdX, hX2]; decide)
    obtain ⟨hed, heX⟩ := mem_erase.mp he
    have heD := hADRows a haA heX
    have hPair (q : Fin 67) (hq : q ∈ X) : A.filter (Bare G q) = {a, b} := by
      have hqa := flipBare (mem_filter.mp hq).2
      have hqbF : q ∈ H.filter (Bare G b) := by simpa only [hSame', X] using hq
      have hqb := flipBare (mem_filter.mp hqbF).2
      symm
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_filter.mpr ⟨haA, hqa⟩
        · exact mem_filter.mpr ⟨hbA, hqb⟩
      · rw [card_pair hba.symm]
        exact (hDContact q (hADRows a haA hq)).le
    refine ⟨e, heD, hed, (hPair d hdX).trans (hPair e heX).symm, ?_⟩
    obtain ⟨J, hJ, hJL, hJ11, hJ6, hKeep, hRet, hTotal⟩ :=
      rank_twelve_no_eight_nine_seven_six_high_terminal ctx hH hAlpha hSp haH ha9 ha7
    have hXJ : X ⊆ J := by
      intro x hx
      exact hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩, (mem_filter.mp hx).1⟩)
    have haJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
    have hbJ : b ∉ J := by
      intro h
      have hdbF : d ∈ H.filter (Bare G b) := by simpa only [hSame', X] using hdX
      have hbd := (mem_filter.mp hdbF).2
      exact hJ h (hXJ hdX) hbd.1.ne hbd.1
    have hFour := rank_twelve_no_eight_nine_seven_terminal_four_a ctx hH hAlpha hSp haH hJ hJ11 hJ6 hRet hTotal
    have hXSel : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)) = J ∩ A := by
      ext x
      simp [A, and_assoc]
    have h4 : (J ∩ A).card = 4 := by
      rw [hXSel] at hFour
      have hSplit := card_sdiff_add_card_inter A J
      rw [inter_comm A J] at hSplit
      have hOut : ({a,b} : Finset _) ⊆ A \ J := by
        intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_sdiff.mpr ⟨haA, haJ⟩
        · exact mem_sdiff.mpr ⟨hbA, hbJ⟩
      have h2 := card_le_card hOut
      rw [card_pair hba.symm] at h2
      omega
    have hOmit : A \ J = {a,b} := by
      symm
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact mem_sdiff.mpr ⟨haA, haJ⟩
        · exact mem_sdiff.mpr ⟨hbA, hbJ⟩
      · have h := card_sdiff_add_card_inter A J
        rw [inter_comm A J, h4, hA6] at h
        rw [card_pair hba.symm]
        omega
    have hFour' : ((J ∩ H).filter (fun z => bareDegree G z = 9 ∧ spokes G H z = 7)).card = 4 := by rw [hXSel, h4]
    have hSat := rank_twelve_no_eight_nine_seven_terminal_four_a_saturated ctx hH hAlpha hSp haH hJ hJL
      hJ11 hJ6 hRet hTotal hFour'
    intro q hq hdq
    have hqJ : q ∉ J := fun h => hJ (hXJ hdX) h hdq.1.ne hdq.1
    have hqNotX : q ∉ X := fun h => hqJ (hXJ h)
    have hqA : A.filter (Bare G q) ⊆ (J ∩ H).filter (Bare G q) := by
      intro x hx
      obtain ⟨hxA, hqx⟩ := mem_filter.mp hx
      refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_, hAH hxA⟩, hqx⟩
      by_contra hn
      have hxO : x ∈ ({a,b} : Finset _) := hOmit ▸ mem_sdiff.mpr ⟨hxA, hn⟩
      simp only [mem_insert, mem_singleton] at hxO
      rcases hxO with rfl | rfl
      · exact hqNotX (mem_filter.mpr ⟨hDH hq, flipBare hqx⟩)
      · apply hqNotX
        change q ∈ H.filter (Bare G a)
        rw [← hSame']
        exact mem_filter.mpr ⟨hDH hq, flipBare hqx⟩
    have hn : d ∉ A.filter (Bare G q) := fun h => disjoint_left.mp hAD (mem_filter.mp h).1 hd
    have hs : insert d (A.filter (Bare G q)) ⊆ (J ∩ H).filter (Bare G q) :=
      insert_subset (mem_filter.mpr ⟨mem_inter.mpr ⟨hXJ hdX, hDH hd⟩, flipBare hdq⟩) hqA
    have hc := card_le_card hs
    rw [card_insert_of_notMem hn] at hc
    change bareContacts G A q + 1 ≤ bareContacts G (J ∩ H) q at hc
    have h2 := hDContact q hq
    have hqa : q ≠ a := fun he => disjoint_left.mp hAD haA (he ▸ hq)
    have ht := hSat.2.2.2.2 q (mem_sdiff.mpr ⟨hDH hq, hqJ⟩) hqa
    omega
  have hNoD (d : Fin 67) (hd : d ∈ D) (e : Fin 67) (he : e ∈ D) : ¬ Bare G d e := by
    obtain ⟨q, hq, hqd, hRows, hNo⟩ := hTwinRow d hd
    exact hNo e he
  have hDAll (d : Fin 67) (hd : d ∈ D) : H.filter (Bare G d) = insert w (A.filter (Bare G d)) := by
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxH, hdx⟩ := mem_filter.mp hx
      by_cases hxw : x = w
      · exact hxw.symm ▸ mem_insert_self _ _
      · have hxU : x ∈ A ∪ D := hP ▸ mem_erase.mpr ⟨hxw, hxH⟩
        exact mem_insert_of_mem (mem_filter.mpr ⟨(mem_union.mp hxU).resolve_right (fun he => hNoD d hd x he hdx), hdx⟩)
    · rw [card_insert_of_notMem (show w ∉ A.filter (Bare G d) from fun h => hwOut (mem_union_left _ (mem_filter.mp h).1)), hDRow d hd]
      change bareContacts G A d + 1 ≤ 3
      rw [hDContact d hd]
  have hwD : H.filter (Bare G w) = D := by
    ext d
    constructor
    · intro hd
      obtain ⟨hdH, hwd⟩ := mem_filter.mp hd
      have hIn : d ∈ A ∪ D := hP ▸ mem_erase.mpr ⟨hwd.1.ne.symm, hdH⟩
      exact (mem_union.mp hIn).resolve_left (fun ha => hwOut (mem_union_right _ (hADRows d ha (mem_filter.mpr ⟨hwH, flipBare hwd⟩))))
    · intro hd
      exact mem_filter.mpr ⟨hDH hd, flipBare (mem_filter.mp ((hDAll d hd).symm ▸ mem_insert_self _ _)).2⟩
  have hw3 : spokes G H w = 3 := by
    have h := (bare_row_cut (G := G) (H := H) w).1
    rw [(bare_row_cut (G := G) (H := H) w).2, hB w hwH] at h
    change (H.filter (Bare G w)).card + spokes G H w = 9 at h
    rw [hwD, hD6] at h
    omega
  refine ⟨w, hwH, hwOut, hP, hD6, hw3, ?_, ?_, ?_⟩
  · intro d hd
    have hdw : Bare G d w := flipBare (mem_filter.mp (hwD.symm ▸ hd)).2
    obtain ⟨e, he, hed, hRows, _⟩ := hTwinRow d hd
    exact ⟨(hDType d hd).2, hdw, hDContact d hd, e, he, hed, by rw [hDAll e he, hDAll d hd, hRows]⟩
  · intro a ha
    have hEq : D.filter (Bare G a) = H.filter (Bare G a) := by
      exact subset_antisymm (filter_subset_filter _ hDH) (fun x hx => mem_filter.mpr ⟨hADRows a ha hx, (mem_filter.mp hx).2⟩)
    change (D.filter (Bare G a)).card = 2
    rw [hEq, hARow a ha]
  · intro x hx
    have hx' := hP ▸ hx
    rcases mem_union.mp hx' with ha | hd
    · have he : (H.erase w).filter (Bare G x) = H.filter (Bare G x) := by
        exact subset_antisymm (filter_subset_filter _ (erase_subset _ _)) (fun y hy =>
          mem_filter.mpr ⟨mem_erase.mpr ⟨fun e => hwOut (mem_union_right _ (e ▸ hADRows x ha hy)), (mem_filter.mp hy).1⟩, (mem_filter.mp hy).2⟩)
      change ((H.erase w).filter (Bare G x)).card = 2
      rw [he, hARow x ha]
    · have he : (H.erase w).filter (Bare G x) = A.filter (Bare G x) := by
        ext y
        have hEq : y ∈ H ∧ Bare G x y ↔ y ∈ insert w (A.filter (Bare G x)) := by
          rw [← hDAll x hd, mem_filter]
        simp only [mem_filter, mem_erase, mem_insert] at hEq ⊢
        have hwA : y ∈ A → y ≠ w := fun hy e => hwOut (mem_union_left _ (e ▸ hy))
        tauto
      change ((H.erase w).filter (Bare G x)).card = 2
      rw [he]
      exact hDContact x hd

#print axioms rank_twelve_no_eight_all_nine_six_a_highs
end Erdos151.Order67
