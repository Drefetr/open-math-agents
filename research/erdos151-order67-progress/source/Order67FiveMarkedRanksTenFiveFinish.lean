import Order67FiveMarkedRanksTenFiveTerminal
import Order67FiveMarkedRanksNineSevenProfiles
import Order67FiveMarkedRanksBudget

/-! The degree-ten five-spoke center is excluded under five isolated hubs. -/

namespace Erdos151.Order67.FiveMarkedRanks

open ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem five_isolated_no_ten_five
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 5)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    {w : Fin 67} (hw : w ∈ H) (hw5 : spokes G H w = 5) (hw10 : bareDegree G w = 10) : False := by
  let U := H.filter fun y => spokes G H y = 8
  let X := H \ U
  let A := bareRow G w ∩ H
  let E := X \ insert w A
  have hA5 : A.card = 5 := by
    have hc := (bare_row_cut (G := G) (H := H) w).1
    change A.card + spokes G H w = bareDegree G w at hc
    omega
  have hwX : w ∈ X := mem_sdiff.mpr ⟨hw,fun h => by have := (mem_filter.mp h).2; omega⟩
  have hwA : w ∉ A := fun h => (mem_filter.mp (mem_inter.mp h).1).2.1.ne rfl
  have hAX : A ⊆ X := by
    intro x hx
    obtain ⟨hxA,hxH⟩ := mem_inter.mp hx
    have hwx := (mem_filter.mp hxA).2
    exact mem_sdiff.mpr ⟨hxH,fun h => hIso x hxH (mem_filter.mp h).2 w hw hwx.1.symm⟩
  have hX8 : X.card = 8 := by
    change (H \ U).card = 8
    rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 5 from hCount]
  have hE2 : E.card = 2 := by
    change (X \ insert w A).card = 2
    rw [card_sdiff_of_subset (insert_subset hwX hAX),card_insert_of_notMem hwA,hA5,hX8]
  have hSymm {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨z,hbz,haz⟩ => h.2 ⟨z,haz,hbz⟩⟩
  obtain ⟨hOld,p,hp,hp9,hp7⟩ :=
    five_isolated_ten_five_old_profile hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hw hw5 hw10
  have hwp := (mem_filter.mp (mem_inter.mp hp).1).2
  have hpH := (mem_inter.mp hp).2
  obtain ⟨I,hI,hpI,hKeep,_,hFirst | hSecond⟩ :=
    five_isolated_nine_seven_profiles hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hpH hp7 hp9
  all_goals
    have hwI : w ∈ I := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hSymm hwp⟩,hw⟩)
    have hwT : w ∈ I ∩ X := mem_inter.mpr ⟨hwI,hwX⟩
  · have hh := (hFirst.2 w hwT).1
    omega
  obtain ⟨hT3,w',hw'T,hw'10,_,hRest,z,hzT,hzw',hz7⟩ := hSecond
  have hww' : w = w' := by
    by_contra hne
    have h9 := hRest w hwT hne
    omega
  subst w'
  have hz9 := hRest z hzT hzw'
  have hTE : I ∩ X = insert w E := by
    have hSub : I ∩ X ⊆ insert w E := by
      intro x hx
      obtain ⟨hxI,hxX⟩ := mem_inter.mp hx
      by_cases hxw : x = w
      · exact mem_insert.mpr (Or.inl hxw)
      have hxA : x ∉ A := fun ha => by
        have h := (mem_filter.mp (mem_inter.mp ha).1).2.1
        exact hI hwI hxI h.ne h
      exact mem_insert_of_mem (mem_sdiff.mpr ⟨hxX,by simp [hxw,hxA]⟩)
    have hwE : w ∉ E := fun h => (mem_sdiff.mp h).2 (mem_insert_self _ _)
    exact eq_of_subset_of_card_le hSub (by rw [card_insert_of_notMem hwE,hE2,hT3])
  have hzE : z ∈ E := by
    have hz : z ∈ insert w E := hTE ▸ hzT
    exact (mem_insert.mp hz).resolve_left hzw'
  have hzH := (mem_sdiff.mp (mem_inter.mp hzT).2).1
  have hzBare : (H.filter (Bare G z)).card = 2 := by
    change bareContacts G H z = 2
    obtain ⟨hc,he⟩ := bare_row_cut (G := G) (H := H) z
    omega
  have hzSub : H.filter (Bare G z) ⊆ A := by
    intro x hx
    obtain ⟨hxH,hzx⟩ := mem_filter.mp hx
    have hxU : x ∉ U := fun hh => hIso x hxH (mem_filter.mp hh).2 z hzH hzx.1.symm
    have hxX : x ∈ X := mem_sdiff.mpr ⟨hxH,hxU⟩
    by_contra hxA
    have hxI : x ∈ I := by
      by_cases hxw : x = w
      · exact hxw.symm ▸ hwI
      · have hxE : x ∈ E := mem_sdiff.mpr ⟨hxX,by simp [hxw,hxA]⟩
        exact (mem_inter.mp (hTE.symm ▸ mem_insert_of_mem hxE)).1
    exact hI (mem_inter.mp hzT).1 hxI hzx.1.ne hzx.1
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (H.filter (Bare G z)).card by rw [hzBare]; decide)
  have haA := hzSub ha
  obtain ⟨K,hK,hzK,hKeepK,hExK,hOne | hTwo⟩ :=
    five_isolated_nine_seven_profiles hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso hzH hz7 hz9
  all_goals
    have hwK : w ∉ K := by
      intro h
      have haK : a ∈ K := hKeepK (mem_inter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩,(mem_filter.mp ha).1⟩)
      have hwa := (mem_filter.mp (mem_inter.mp haA).1).2.1
      exact hK h haK hwa.ne hwa
  · obtain ⟨hT4,hGrade⟩ := hOne
    have hA2 : ((K ∩ X) ∩ A).card ≤ 2 := by
      have hSub : (K ∩ X) ∩ A ⊆ K.filter (Bare G w) := by
        intro x hx
        obtain ⟨hxT,hxA⟩ := mem_inter.mp hx
        exact mem_filter.mpr ⟨(mem_inter.mp hxT).1,(mem_filter.mp (mem_inter.mp hxA).1).2⟩
      exact (card_le_card hSub).trans (hExK w hwK hzw'.symm)
    have hCover : K ∩ X ⊆ ((K ∩ X) ∩ A) ∪ E.erase z := by
      intro x hx
      by_cases hxA : x ∈ A
      · exact mem_union_left _ (mem_inter.mpr ⟨hx,hxA⟩)
      · obtain ⟨hxK,hxX⟩ := mem_inter.mp hx
        have hxw : x ≠ w := fun h => hwK (h ▸ hxK)
        have hxz : x ≠ z := fun h => hzK (h ▸ hxK)
        exact mem_union_right _ (mem_erase.mpr ⟨hxz,mem_sdiff.mpr ⟨hxX,by simp [hxw,hxA]⟩⟩)
    have hh := (card_le_card hCover).trans (card_union_le _ _)
    rw [hT4,card_erase_of_mem hzE,hE2] at hh
    omega
  · obtain ⟨_,y,hyT,hy10,_,_⟩ := hTwo
    obtain ⟨hyK,hyX⟩ := mem_inter.mp hyT
    have hyw : y ≠ w := fun h => hwK (h ▸ hyK)
    by_cases hyA : y ∈ A
    · have h9 := hOld y hyA
      omega
    · have hyE : y ∈ E := mem_sdiff.mpr ⟨hyX,by simp [hyw,hyA]⟩
      have hyI : y ∈ I ∩ X := hTE.symm ▸ mem_insert_of_mem hyE
      have h9 := hRest y hyI hyw
      omega

#print axioms five_isolated_no_ten_five
end Erdos151.Order67.FiveMarkedRanks
