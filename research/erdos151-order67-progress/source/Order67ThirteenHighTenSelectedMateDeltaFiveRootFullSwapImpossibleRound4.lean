import Order67ThirteenHighTenSelectedMateSelectedCutEraseRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveDeficientCycleRound4
/-! The rooted deficient-mate successor cannot insert the root and a full omitted column. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem bare_flip_five_root_insert {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩
open Classical in
theorem thirteen_ten_delta_five_deficient_mate_root_full_column_swap_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y p : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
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
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hyJ : y ∉ J) (hyKeep : 8 ≤ bareContacts G J y)
    (hRawCap : (∑ a ∈ J, bareDegree G a) ≤ 70)
    (hDisj : Disjoint J K) (hRowsub : (bareRow G y ∩ H) ⊆ J)
    (hvJ : v ∈ J)
    (hp : p ∈ (((H \ K).erase v).erase z).erase u)
    (hpJ : p ∈ J) (hpNotRow : p ∉ bareRow G y) : False := by
  let T := K ∩ H
  let S := (T.erase w).erase y
  let R := bareRow G y ∩ H
  have hyT := mem_of_mem_erase hy
  have hyw := (mem_erase.mp hy).1
  have hy9 := hOther y hyT hyw
  have hS3 : S.card = 3 := by
    have hyTw : y ∈ T.erase w := mem_erase.mpr ⟨hyw,hyT⟩
    change ((T.erase w).erase y).card = 3
    rw [card_erase_of_mem hyTw,card_erase_of_mem hw]
    change (K ∩ H).card - 1 - 1 = 3
    omega
  have hR4 : R.card = 4 := by
    have hh := (Erdos151.Order67.ManyHigh.bare_row_cut (G := G) (H := H) y).1
    change R.card + spokes G H y = bareDegree G y at hh
    omega
  have huOuter := (mem_erase.mp hu).2
  have huHout := (mem_erase.mp huOuter).2
  have huH := (mem_sdiff.mp huHout).1
  have huv := (mem_erase.mp huOuter).1
  have hWsplit := bare_grade_spoke_split (G := G) (H := H) w
  have hWone : (H.filter (Bare G w)).card ≤ 1 := by
    change bareContacts G H w ≤ 1
    omega
  have hwU : u ∈ H.filter (Bare G w) := mem_filter.mpr ⟨huH,hwu⟩
  have hWmiss (q : Fin 67) (hqH : q ∈ H) (hqu : q ≠ u) : ¬ Bare G q w := by
    intro hqw
    have hqW : q ∈ H.filter (Bare G w) := mem_filter.mpr ⟨hqH,bare_flip_five_root_insert hqw⟩
    have he := card_le_one.mp hWone u hwU q hqW
    exact hqu he.symm
  let P := T.filter (Bare G u)
  have hwP : w ∈ P := mem_filter.mpr ⟨hw,bare_flip_five_root_insert hwu⟩
  have hyu : ¬ Bare G y u := by
    intro hyu
    have hyP : y ∈ P := mem_filter.mpr ⟨hyT,bare_flip_five_root_insert hyu⟩
    have hh : 1 < P.card := one_lt_card.mpr ⟨w,hwP,y,hyP,hyw.symm⟩
    change P.card = 1 at huContact
    omega
  have hCols := thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hDelta hz hzContact hu huContact
  obtain ⟨_,hVcontacts,_⟩ := thirteen_ten_grade_nine_root_low_anchors_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 (mem_sdiff.mp hv).2 hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hSout : S ⊆ univ \ J := by
    intro q hq
    have hqT := mem_of_mem_erase (mem_of_mem_erase hq)
    have hqK := (mem_inter.mp hqT).1
    have hqJ : q ∉ J := fun hj => (disjoint_left.mp hDisj) hj hqK
    exact mem_sdiff.mpr ⟨mem_univ q,hqJ⟩
  have hyS : y ∉ S := by simp [S]
  have hvR : v ∉ R := by
    intro hvR
    have hvA := (mem_inter.mp hvR).1
    exact hNoVY (mem_filter.mp hvA).2.1.symm
  have hpR : p ∉ R := fun he => hpNotRow (mem_inter.mp he).1
  have hpv : p ≠ v := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp).2).2).1
  have hpu : p ≠ u := (mem_erase.mp hp).1
  have hvu : v ≠ u := huv.symm
  have hVcross : 3 ≤ bareContacts G S v := by
    have hW := hWmiss v (mem_sdiff.mp hv).1 hvu
    have hErase := thirteen_ten_erase_selected_mark_contact_exact_round4 hyT hW
    have hYmiss : ¬ Bare G v y := fun h => hNoVY h.1
    simp only [hYmiss,if_false,add_zero] at hErase
    change bareContacts G S v = bareContacts G T v at hErase
    change bareContacts G T v = 3 at hVcontacts
    omega
  have hpYmiss : ¬ Bare G p y := by
    intro hpy
    have hYP := bare_flip_five_root_insert hpy
    have hpA : p ∈ bareRow G y := mem_filter.mpr ⟨mem_univ p,hYP⟩
    exact hpNotRow hpA
  have hpHout := (mem_erase.mp (mem_erase.mp (mem_erase.mp hp).2).2).2
  have hpH := (mem_sdiff.mp hpHout).1
  have hPcross : 2 ≤ bareContacts G S p := by
    have hpContact := (hCols p hp).1
    have hW := hWmiss p hpH hpu
    have hErase := thirteen_ten_erase_selected_mark_contact_exact_round4 hyT hW
    simp only [hpYmiss,if_false,add_zero] at hErase
    change bareContacts G S p = bareContacts G T p at hErase
    change bareContacts G T p = 2 at hpContact
    omega
  have hRcross (r : Fin 67) (hr : r ∈ R) : 1 ≤ bareContacts G S r := by
    have hrA := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hyr := (mem_filter.mp hrA).2
    have hrK : r ∉ K := by
      intro hrK
      exact hK (mem_inter.mp hyT).1 hrK hyr.1.ne hyr.1
    have hrv : r ≠ v := fun he => hvR (he ▸ hr)
    have hru : r ≠ u := fun he => hyu (he ▸ hyr)
    have hrz : r ≠ z := by
      intro he
      have hzy : Bare G z y := bare_flip_five_root_insert (he ▸ hyr)
      have hyF : y ∈ T.filter (Bare G z) := mem_filter.mpr ⟨hyT,hzy⟩
      have hpos : 0 < bareContacts G T z := card_pos.mpr ⟨y,hyF⟩
      change bareContacts G T z = 0 at hzContact
      omega
    have hrCols : r ∈ (((H \ K).erase v).erase z).erase u :=
      mem_erase.mpr ⟨hru,mem_erase.mpr ⟨hrz,mem_erase.mpr ⟨hrv,mem_sdiff.mpr ⟨hrH,hrK⟩⟩⟩⟩
    have hrContact := (hCols r hrCols).1
    have hW := hWmiss r hrH hru
    have hErase := thirteen_ten_erase_selected_mark_contact_exact_round4 hyT hW
    have hry : Bare G r y := bare_flip_five_root_insert hyr
    simp only [hry,if_true] at hErase
    change bareContacts G S r + 1 = bareContacts G T r at hErase
    change bareContacts G T r = 2 at hrContact
    omega
  exact thirteen_ten_raw_seventy_root_two_contact_insertion_impossible_round4
    hG hNo14 hAlpha hJ hJ10 hyJ hyKeep hRawCap hS3 hSout hyS hR4 hRowsub
      hvJ hpJ hpv.symm hvR hpR hRcross hVcross hPcross

#print axioms thirteen_ten_delta_five_deficient_mate_root_full_column_swap_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
