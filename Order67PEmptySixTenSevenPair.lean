import Order67PEmptySixTenSevenLeaves
import Order67PEmptySevenMixedPair

/-! The two nonhub highs selected at a grade-ten seven-spoke terminal. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem noP_six_ten_seven_pair
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    {u : Fin 67} (hu : u ∈ H) (hu7 : spokes G H u = 7)
    (hb : bareDegree G u = 10) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ U).card = 5 ∧
      bareRow G u ∩ H ⊆ J ∧
      ∃ a d : Fin 67, J ∩ X = {a,d} ∧ a ≠ d ∧
        bareDegree G a = 10 ∧ spokes G H a = 7 ∧ bareContacts G U a = 1 ∧
        bareDegree G d = 10 ∧ spokes G H d = 6 ∧ bareContacts G U d = 0 ∧
        (∀ z ∈ X, z ∉ J → z ≠ u → 2 ≤ bareContacts G (J ∩ H) z) := by
  intro U X
  obtain ⟨J,_,hJ,_,hn,ht,hk,_,_,hKeep,hBudget,hGrades⟩ :=
    noP_six_ten_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hu hu7 hb
  change (J ∩ U).card = 5 at hk
  have hX2 : (J ∩ X).card = 2 := by
    have hPart := card_sdiff_add_card_inter (J ∩ H) U
    have hUH : U ⊆ H := filter_subset _ _
    have hEq : J ∩ H ∩ U = J ∩ U := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
    have hDiff : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
    rw [hEq,hDiff,ht,hk] at hPart
    omega
  obtain ⟨a,d,had,hPair⟩ := card_eq_two.mp hX2
  have ha : a ∈ J ∩ X := hPair.symm ▸ (by simp : a ∈ ({a,d} : Finset (Fin 67)))
  have hd : d ∈ J ∩ X := hPair.symm ▸ (by simp : d ∈ ({a,d} : Finset (Fin 67)))
  have hXgrade (x : Fin 67) (hx : x ∈ J ∩ X) :
      bareDegree G x = 10 ∧ (spokes G H x = 6 ∨ spokes G H x = 7) ∧ x ∈ J ∩ H := by
    obtain ⟨hxJ,hxH,hxU⟩ := mem_inter.mp hx |>.imp_right mem_sdiff.mp
    have hxS : x ∈ J ∩ H := mem_inter.mpr ⟨hxJ,hxH⟩
    have hx8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    have hg := hGrades x hxS
    rw [if_neg hx8] at hg
    have hs := hSpokes x hxH
    exact ⟨hg.1,by omega,hxS⟩
  change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
    (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤ 1 at hBudget
  have hδ : (∑ x ∈ J ∩ H, (7 - spokes G H x)) ≤ 1 := by omega
  have hNotBoth6 (x y : Fin 67) (hx : x ∈ J ∩ X) (hy : y ∈ J ∩ X) (hne : x ≠ y)
      (hx6 : spokes G H x = 6) (hy6 : spokes G H y = 6) : False := by
    have hSub : ({x,y} : Finset (Fin 67)) ⊆ J ∩ H :=
      insert_subset (hXgrade x hx).2.2 (singleton_subset_iff.mpr (hXgrade y hy).2.2)
    have hh := sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)
      (f := fun z => 7 - spokes G H z)
    simp [hne,hx6,hy6] at hh
    omega
  have hUO : (U \ J).card = 1 := by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hk,show U.card = 6 from hCount] at hh
    omega
  have hSpokeSub (x : Fin 67) (hx : x ∈ J) : U.filter (Bare G x) ⊆ U \ J := by
    intro v hv
    obtain ⟨hvU,hxv⟩ := mem_filter.mp hv
    exact mem_sdiff.mpr ⟨hvU,fun hvJ => hJ hx hvJ hxv.1.ne hxv.1⟩
  have hShared (x y : Fin 67) (hx : x ∈ J ∩ X) (hy : y ∈ J ∩ X)
      (hxL : 0 < bareContacts G U x) (hyL : 0 < bareContacts G U y) : x = y := by
    obtain ⟨v,hvx⟩ := card_pos.mp hxL
    obtain ⟨w,hwy⟩ := card_pos.mp hyL
    have hvw : v = w := by
      obtain ⟨z,hz⟩ := card_eq_one.mp hUO
      have hvz : v ∈ ({z} : Finset (Fin 67)) := hz ▸ hSpokeSub x (mem_inter.mp hx).1 hvx
      have hwz : w ∈ ({z} : Finset (Fin 67)) := hz ▸ hSpokeSub y (mem_inter.mp hy).1 hwy
      exact (mem_singleton.mp hvz).trans (mem_singleton.mp hwz).symm
    subst w
    obtain ⟨hvH,hv8⟩ := mem_filter.mp (mem_filter.mp hvx).1
    have hxv := (mem_filter.mp hvx).2
    have hyv := (mem_filter.mp hwy).2
    have hvx' : Bare G v x := ⟨hxv.1.symm,fun ⟨z,hvz,hxz⟩ => hxv.2 ⟨z,hxz,hvz⟩⟩
    exact (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
      hvH hv8 (mem_inter.mp (hXgrade x hx).2.2).2 hvx' y
      (mem_inter.mp (hXgrade y hy).2.2).2 hyv.1.symm).symm
  have hProfile (x y : Fin 67) (hx : x ∈ J ∩ X) (hy : y ∈ J ∩ X)
      (hne : x ≠ y) (hx7 : spokes G H x = 7) :
      bareDegree G x = 10 ∧ spokes G H x = 7 ∧ bareContacts G U x = 1 ∧
        bareDegree G y = 10 ∧ spokes G H y = 6 ∧ bareContacts G U y = 0 := by
    obtain ⟨hx10,_,hxS⟩ := hXgrade x hx
    obtain ⟨hy10,hy67,hyS⟩ := hXgrade y hy
    have hxPos := (noP_six_ten_seven_leaf_count hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (mem_inter.mp hxS).2 hx7 hx10).1
    change 1 ≤ bareContacts G U x at hxPos
    have hxCap := (card_le_card (hSpokeSub x (mem_inter.mp hx).1)).trans hUO.le
    have hy0 : bareContacts G U y = 0 := by
      by_contra he
      exact hne (hShared x y hx hy (by omega) (by omega))
    have hy6 : spokes G H y = 6 := by
      rcases hy67 with h | h
      · exact h
      · have hyPos := (noP_six_ten_seven_leaf_count hG hNo14 hH hLow hSpokes hAlpha hP hCount
          (mem_inter.mp hyS).2 h hy10).1
        change 1 ≤ bareContacts G U y at hyPos
        omega
    change bareContacts G U x ≤ 1 at hxCap
    exact ⟨hx10,hx7,by omega,hy10,hy6,hy0⟩
  have hQuota (y : Fin 67) (hy : y ∈ J ∩ X) (hy6 : spokes G H y = 6)
      (z : Fin 67) (hz : z ∈ X) (hzJ : z ∉ J) (hzu : z ≠ u) :
      2 ≤ bareContacts G (J ∩ H) z := by
    have hOne := single_le_sum (s := J ∩ H) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (hXgrade y hy).2.2
    rw [hy6] at hOne
    obtain ⟨hzH,hzU⟩ := mem_sdiff.mp hz
    have hShort := single_le_sum (s := (H \ J).erase u)
      (f := fun x => 2 - bareContacts G (J ∩ H) x - (if x ∈ U then 1 else 0))
      (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨hzu,mem_sdiff.mpr ⟨hzH,hzJ⟩⟩)
    simp only [if_neg hzU,Nat.sub_zero] at hShort
    omega
  refine ⟨J,hJ,hn,hk,hKeep,?_⟩
  rcases (hXgrade a ha).2.1 with ha6 | ha7
  · have hd7 : spokes G H d = 7 := by
      rcases (hXgrade d hd).2.1 with hd6 | hd7
      · exact (hNotBoth6 a d ha hd had ha6 hd6).elim
      · exact hd7
    obtain ⟨hd10,hd7,hdL,ha10,ha6,haL⟩ := hProfile d a hd ha had.symm hd7
    exact ⟨d,a,hPair.trans (pair_comm a d),had.symm,hd10,hd7,hdL,ha10,ha6,haL,hQuota a ha ha6⟩
  · obtain ⟨ha10,ha7,haL,hd10,hd6,hdL⟩ := hProfile a d ha hd had ha7
    exact ⟨a,d,hPair,had,ha10,ha7,haL,hd10,hd6,hdL,hQuota d hd hd6⟩

#print axioms noP_six_ten_seven_pair
end Erdos151.Order67.ThirteenHighThirteen