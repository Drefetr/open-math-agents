import Order67ThirteenHighTenSelectedMateSuccessorFourPlusTwoRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveFourColumnsRound4
import Order67ThirteenHighTenSelectedMateOneCutEraseRound4
/-! A successor cannot add one residual selected high and one full omitted column. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem bare_flip_five_mixed {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩
open Classical in
theorem thirteen_ten_delta_five_selected_full_successor_impossible_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y p q a : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hOther : ∀ t ∈ K ∩ H, t ≠ w → bareDegree G t = 9)
    (hDelta : (∑ t ∈ K ∩ H, (7 - spokes G H t)) = 5)
    (hz : z ∈ (H.filter (fun t => spokes G H t = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z) (hwu : Bare G w u)
    (huContact : bareContacts G (K ∩ H) u = 1)
    (hy : y ∈ (K ∩ H).erase w) (hy5 : spokes G H y = 5)
    (hNoVY : ¬ G.Adj v y)
    {J : Finset (Fin 67)} (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hyJ : y ∉ J) (hyKeep : 8 ≤ bareContacts G J y)
    (hRawCap : (∑ r ∈ J, bareDegree G r) ≤ 70)
    (ha : a ∈ bareRow G y \ H) (hp : p ∈ ((K ∩ H).erase w).erase y)
    (hpPrivate : OrdinaryPrivateAt G (bareRow G y) a p) (hpJ : p ∈ J)
    (hq : q ∈ (((H \ K).erase v).erase z).erase u) (hqJ : q ∈ J)
    (hqNotRow : q ∉ bareRow G y) (hRowsub : (bareRow G y ∩ H) ⊆ J)
    (hSout : ((((K ∩ H).erase w).erase y).erase p) ⊆ univ \ J) : False := by
  let T := K ∩ H
  let S := (T.erase w).erase y
  let U := S.erase p
  let R := bareRow G y ∩ H
  have hyT := mem_of_mem_erase hy
  obtain ⟨hS3,hR4,hRcross,_⟩ := thirteen_ten_delta_five_deficient_root_miss_four_columns_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8
      hw hw8 hw7 hOther hDelta hz hzContact hu hwu huContact hy hy5 hNoVY
  have hpS : p ∈ S := hp
  have hU2 : U.card = 2 := by
    change (S.erase p).card = 2
    rw [card_erase_of_mem hpS,hS3]
  have hyU : y ∉ U := by simp [U,S]
  have hRcrossU (r : Fin 67) (hr : r ∈ R) : 1 ≤ bareContacts G U r := by
    have hrA := (mem_inter.mp hr).1
    have hrH := (mem_inter.mp hr).2
    have hra : r ≠ a := by intro he; subst r; exact (mem_sdiff.mp ha).2 hrH
    have hpr : ¬ G.Adj p r := hpPrivate.2.2 r hrA hra
    have hrp : ¬ Bare G r p := fun h => hpr h.1.symm
    have hErase := thirteen_ten_erase_one_contact_exact_round4 (G := G) (q := r) hpS
    simp only [hrp,if_false,add_zero] at hErase
    change bareContacts G U r = bareContacts G S r at hErase
    have hh := hRcross r hr
    change 1 ≤ bareContacts G S r at hh
    omega
  have hCols := thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hDelta hz hzContact hu huContact
  have hqContact := (hCols q hq).1
  have hqHout := (mem_erase.mp (mem_erase.mp (mem_erase.mp hq).2).2).2
  have hqH := (mem_sdiff.mp hqHout).1
  have hqK := (mem_sdiff.mp hqHout).2
  have hpT := mem_of_mem_erase (mem_of_mem_erase hp)
  have hpK := (mem_inter.mp hpT).1
  have hqp : q ≠ p := fun he => hqK (he ▸ hpK)
  have hqpMiss : ¬ Bare G q p := by
    intro h
    exact hJ hqJ hpJ hqp h.1
  have huOuter := (mem_erase.mp hu).2
  have huH := (mem_sdiff.mp (mem_erase.mp huOuter).2).1
  have hqu : q ≠ u := (mem_erase.mp hq).1
  have hWsplit := bare_grade_spoke_split (G := G) (H := H) w
  have hWone : (H.filter (Bare G w)).card ≤ 1 := by
    change bareContacts G H w ≤ 1
    omega
  have hwU : u ∈ H.filter (Bare G w) := mem_filter.mpr ⟨huH,hwu⟩
  have hWmiss : ¬ Bare G q w := by
    intro hqw
    have hqW : q ∈ H.filter (Bare G w) := mem_filter.mpr ⟨hqH,bare_flip_five_mixed hqw⟩
    have he := card_le_one.mp hWone u hwU q hqW
    exact hqu he.symm
  have hYmiss : ¬ Bare G q y := by
    intro hqy
    exact hqNotRow (mem_filter.mpr ⟨mem_univ q,bare_flip_five_mixed hqy⟩)
  have hErase := thirteen_ten_erase_selected_mark_contact_exact_round4 hyT hWmiss
  simp only [hYmiss,if_false,add_zero] at hErase
  change bareContacts G S q = bareContacts G T q at hErase
  change bareContacts G T q = 2 at hqContact
  have hEraseP := thirteen_ten_erase_one_contact_exact_round4 (G := G) (q := q) hpS
  simp only [hqpMiss,if_false,add_zero] at hEraseP
  change bareContacts G U q = bareContacts G S q at hEraseP
  have hQcross : 2 ≤ bareContacts G U q := by omega
  have hqR : q ∉ R := fun h => hqNotRow (mem_inter.mp h).1
  exact thirteen_ten_raw_seventy_four_plus_two_crossings_impossible_round4
    hG hNo14 hAlpha hJ hJ10 hyJ hyKeep hRawCap hU2 hSout hyU hR4 hRowsub hqJ hqR hRcrossU hQcross

#print axioms thirteen_ten_delta_five_selected_full_successor_impossible_round4
end
end Erdos151.Order67.ElevenHighThirteen
