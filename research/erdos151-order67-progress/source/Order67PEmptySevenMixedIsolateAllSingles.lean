import Order67PEmptySevenMixedIsolateTerminal
import Order67PEmptyEightMixedZeroPairTerminalShape

/-! Terminal shapes when all six centers have one hub leaf. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_isolate_all_single_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∀ x ∈ X, bareContacts G U x = 1) →
    ∀ z ∈ U, bareContacts G H z = 0 →
    ∀ u ∈ U, ∀ p ∈ X, Bare G u p →
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ OrdinaryLocal G J ∧ p ∈ J ∧ u ∉ J ∧
      z ∈ J ∧ J.card = 12 ∧ (J ∩ H).card = 7 ∧ bareContacts G (J \ H) u = 5 ∧
      (∀ a ≠ u, bareContacts G J a ≤ 2) ∧
      (((J ∩ U).card = 6 ∧ U \ J = {u} ∧ 3 ≤ bareContacts G X p) ∨
        ((J ∩ U).card = 5 ∧ ∃ a b, a ≠ b ∧ J ∩ X = {a,b} ∧
          bareContacts G X a = 3 ∧ bareContacts G X b = 1 ∧
          ∀ y ∈ X \ J, bareContacts G ({a,b} : Finset (Fin 67)) y = 1)) := by
  intro U X hSingle z hz hz0 u hu p hp hup
  obtain ⟨J,hJ,hLocal,hpJ,huJ,hn,ht,hLow5,_,hCap,hCases⟩ :=
    noP_seven_mixed_isolate_terminal_profile hG hNo14 hH hLow hSpokes
      hAlpha hP hCount z hz hz0 u hu p hp hup
  have hUH : U ⊆ H := filter_subset _ _
  have huOut : u ∈ U \ J := mem_sdiff.mpr ⟨hu,huJ⟩
  have hPart := card_sdiff_add_card_inter U J
  rw [inter_comm U J, show U.card = 7 from hCount] at hPart
  have hRev {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨c,hcb,hca⟩ => h.2 ⟨c,hca,hcb⟩⟩
  have hXZ (a : Fin 67) (ha : a ∈ X) :
      bareContacts G X a + 1 + spokes G H a = bareDegree G a := by
    have hh := bareContacts_partition (G := G) (I := H) (H := U) a
    rw [inter_eq_right.mpr hUH] at hh
    change bareContacts G X a + bareContacts G U a = bareContacts G H a at hh
    obtain ⟨hc,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) a
    have hOne := hSingle a ha
    omega
  rcases hCases with ⟨h6,hzJ,hb,hc⟩ | ⟨h5,hzJ,_⟩ | ⟨h5,hzJ,a,b,hab,hAB,ha10,ha6,hb9,hb7,hSat,_⟩
  · refine ⟨J,hJ,hLocal,hpJ,huJ,hzJ,hn,ht,hLow5,hCap,Or.inl ⟨h6,?_,?_⟩⟩
    · exact (eq_of_subset_of_card_le (singleton_subset_iff.mpr huOut)
        (by rw [card_singleton]; change (J ∩ U).card = 6 at h6; omega)).symm
    · have hh := hXZ p hp
      omega
  · exfalso
    have huz : u ≠ z := fun he => by
      have hh : 0 < bareContacts G H z := card_pos.mpr
        ⟨p,mem_filter.mpr ⟨(mem_sdiff.mp hp).1,he ▸ hup⟩⟩
      omega
    have hOut : U \ J = ({u,z} : Finset (Fin 67)) := by
      symm
      apply eq_of_subset_of_card_le
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact huOut
        · obtain rfl := mem_singleton.mp hx
          exact mem_sdiff.mpr ⟨hz,hzJ⟩
      · rw [card_pair huz]
        change (J ∩ U).card = 5 at h5
        omega
    have hOnly : J ∩ X ⊆ {p} := by
      intro x hx
      obtain ⟨hxJ,hxX⟩ := mem_inter.mp hx
      have hxPos : 0 < bareContacts G U x := by rw [hSingle x hxX]; decide
      obtain ⟨v,hv⟩ := card_pos.mp hxPos
      obtain ⟨hvU,hxv⟩ := mem_filter.mp hv
      have hvOut : v ∈ U \ J := mem_sdiff.mpr ⟨hvU,fun hvJ => hJ hxJ hvJ hxv.1.ne hxv.1⟩
      rw [hOut] at hvOut
      rcases mem_insert.mp hvOut with rfl | hv
      · exact mem_singleton.mpr (noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14
          hH hLow hSpokes hAlpha hP (hUH hu) (mem_filter.mp hu).2 (mem_sdiff.mp hp).1
          hup x (mem_sdiff.mp hxX).1 hxv.1.symm)
      · obtain rfl := mem_singleton.mp hv
        have hh : 0 < bareContacts G H v := card_pos.mpr
          ⟨x,mem_filter.mpr ⟨(mem_sdiff.mp hxX).1,hRev hxv⟩⟩
        omega
    have hWidth := card_le_card hOnly
    rw [card_singleton] at hWidth
    have hXEq : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
    have hUEq : J ∩ H ∩ U = J ∩ U := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
    have hSplit := card_sdiff_add_card_inter (J ∩ H) U
    rw [hXEq,hUEq] at hSplit
    change (J ∩ U).card = 5 at h5
    omega
  · have haX : a ∈ X := (mem_inter.mp (hAB ▸ (by simp : a ∈ ({a,b} : Finset (Fin 67))))).2
    have hbX : b ∈ X := (mem_inter.mp (hAB ▸ (by simp : b ∈ ({a,b} : Finset (Fin 67))))).2
    have hRa := hXZ a haX
    have hRb := hXZ b hbX
    have hMate (c : Fin 67) (hc : c ∈ X) :
        ∃ w ∈ U, Bare G w c := by
      obtain ⟨w,hw⟩ := card_pos.mp (show 0 < bareContacts G U c by
        rw [hSingle c hc]; decide)
      exact ⟨w,(mem_filter.mp hw).1,hRev (mem_filter.mp hw).2⟩
    obtain ⟨v,hv,hva⟩ := hMate a haX
    obtain ⟨w,hw,hwb⟩ := hMate b hbX
    have hUniq (r : Fin 67) (hr : r ∈ U) (c d : Fin 67) (hc : c ∈ X) (hd : d ∈ X)
        (hrc : Bare G r c) (hrd : Bare G r d) : d = c :=
      noP_eight_spoke_bare_high_mate_unique_ordinary hG hNo14 hH hLow hSpokes hAlpha hP
        (hUH hr) (mem_filter.mp hr).2 (mem_sdiff.mp hc).1 hrc d (mem_sdiff.mp hd).1 hrd.1
    have hvw : v ≠ w := fun he => hab (hUniq v hv a b haX hbX hva (he.symm ▸ hwb)).symm
    have haJ := (mem_inter.mp (hAB ▸ (by simp : a ∈ ({a,b} : Finset (Fin 67))))).1
    have hbJ := (mem_inter.mp (hAB ▸ (by simp : b ∈ ({a,b} : Finset (Fin 67))))).1
    have hvOut : v ∈ U \ J := mem_sdiff.mpr ⟨hv,fun he => hJ he haJ hva.1.ne hva.1⟩
    have hwOut : w ∈ U \ J := mem_sdiff.mpr ⟨hw,fun he => hJ he hbJ hwb.1.ne hwb.1⟩
    have hOut : U \ J = ({v,w} : Finset (Fin 67)) := by
      symm
      apply eq_of_subset_of_card_le
      · intro x hx
        rcases mem_insert.mp hx with rfl | hx
        · exact hvOut
        · obtain rfl := mem_singleton.mp hx
          exact hwOut
      · rw [card_pair hvw]
        change (J ∩ U).card = 5 at h5
        omega
    have hXEq : (J ∩ H) \ U = J ∩ X := by ext x; simp [X,and_assoc]
    have hUEq : J ∩ H ∩ U = J ∩ U := by
      ext x
      simp only [mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hUH h.2⟩,h.2⟩⟩
    refine ⟨J,hJ,hLocal,hpJ,huJ,hzJ,hn,ht,hLow5,hCap,
      Or.inr ⟨h5,a,b,hab,hAB,by omega,by omega,?_⟩⟩
    intro y hy
    obtain ⟨hyX,hyJ⟩ := mem_sdiff.mp hy
    have hOne : bareContacts G (J ∩ U) y = 1 := by
      have hEq : (J ∩ U).filter (Bare G y) = U.filter (Bare G y) := by
        apply Subset.antisymm (filter_subset_filter _ inter_subset_right)
        intro x hx
        obtain ⟨hxU,hyx⟩ := mem_filter.mp hx
        refine mem_filter.mpr ⟨mem_inter.mpr ⟨?_,hxU⟩,hyx⟩
        by_contra hxJ
        have hxOut : x ∈ U \ J := mem_sdiff.mpr ⟨hxU,hxJ⟩
        rw [hOut] at hxOut
        rcases mem_insert.mp hxOut with rfl | hx
        · exact hyJ ((hUniq x hv a y haX hyX hva (hRev hyx)).symm ▸ haJ)
        · obtain rfl := mem_singleton.mp hx
          exact hyJ ((hUniq x hw b y hbX hyX hwb (hRev hyx)).symm ▸ hbJ)
      change ((J ∩ U).filter (Bare G y)).card = 1
      rw [hEq]
      exact hSingle y hyX
    have hSplit := bareContacts_partition (G := G) (I := J ∩ H) (H := U) y
    rw [hXEq,hAB,hUEq,hOne,hSat y hy] at hSplit
    omega

#print axioms noP_seven_mixed_isolate_all_single_terminal


open Classical in
/-- At full capacity each discarded low that meets the isolate also meets another hub. -/
theorem six_hubs_through_three_discarded_lows
    {G : SimpleGraph (Fin 67)} {L C : Finset (Fin 67)} {z : Fin 67}
    (hL : L.card = 6) (hC : C.card = 3) (hz : z ∈ L)
    (hEach : ∀ x ∈ L, 0 < bareContacts G C x)
    (hCap : ∀ y ∈ C, bareContacts G L y ≤ 2) :
    ∃ y ∈ C, ∃ v ∈ L.erase z, Bare G z y ∧ Bare G y v := by
  have hLower : 6 ≤ ∑ x ∈ L, bareContacts G C x := by
    calc
      6 = ∑ x ∈ L, (1 : ℕ) := by simp [hL]
      _ ≤ ∑ x ∈ L, bareContacts G C x := sum_le_sum fun x hx => hEach x hx
  rw [sum_bareContacts_comm] at hLower
  obtain ⟨y,hy⟩ := card_pos.mp (hEach z hz)
  obtain ⟨hyC,hzy⟩ := mem_filter.mp hy
  have hRest : (∑ x ∈ C.erase y, bareContacts G L x) ≤ 4 := by
    calc
      _ ≤ ∑ x ∈ C.erase y, (2 : ℕ) := sum_le_sum fun x hx => hCap x (mem_erase.mp hx).2
      _ = 4 := by rw [sum_const,card_erase_of_mem hyC,hC]; decide
  have hSum := sum_erase_add C (fun x => bareContacts G L x) hyC
  have hy2 : bareContacts G L y = 2 := by have := hCap y hyC; omega
  have hyz : Bare G y z := ⟨hzy.1.symm,fun ⟨w,hwy,hwz⟩ => hzy.2 ⟨w,hwz,hwy⟩⟩
  let N := L.filter (Bare G y)
  have hzN : z ∈ N := mem_filter.mpr ⟨hz,hyz⟩
  have hPos : 0 < (N.erase z).card := by
    rw [card_erase_of_mem hzN]
    change 0 < bareContacts G L y - 1
    omega
  obtain ⟨v,hv⟩ := card_pos.mp hPos
  obtain ⟨hvz,hvN⟩ := mem_erase.mp hv
  obtain ⟨hvL,hyv⟩ := mem_filter.mp hvN
  exact ⟨y,hyC,v,mem_erase.mpr ⟨hvz,hvL⟩,hzy,hyv⟩

#print axioms six_hubs_through_three_discarded_lows
end Erdos151.Order67.ThirteenHighThirteen
