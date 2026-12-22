import Order67ThirteenHighTenSelectedMateDeltaFiveSingleColumnsRound4
import Order67ThirteenHighTenSelectedMateDeltaSixFourCycleRound4
import Order67ThirteenHighTenSelectedMateDeltaFiveRowRound4
/-! If the actual mate is the deficient column, the five-spoke selected high has a bare cycle. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem bare_flip_delta_five_cycle {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩

open Classical in
theorem thirteen_ten_delta_five_deficient_mate_actual_four_cycle_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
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
    (hRest6 : ∀ x ∈ ((K ∩ H).erase w).erase y, spokes G H x = 6) :
    ∃ t ∈ ((K ∩ H).erase w).erase y, ∃ r₁ ∈ H \ K, ∃ r₂ ∈ H \ K,
      r₁ ≠ u ∧ r₂ ≠ u ∧ r₁ ≠ r₂ ∧ Bare G y r₁ ∧ Bare G y r₂ ∧
        Bare G t r₁ ∧ Bare G t r₂ ∧ bareDegree G t = 9 ∧
        spokes G H t = 6 ∧ PureAt G t := by
  let T := K ∩ H
  let R := H.filter (Bare G y)
  have hyT := mem_of_mem_erase hy
  have hyw := (mem_erase.mp hy).1
  have hy9 := hOther y hyT hyw
  have hYsplit := bare_grade_spoke_split (G := G) (H := H) y
  have hR4 : R.card = 4 := by
    change bareContacts G H y = 4
    omega
  have huH := (mem_sdiff.mp (mem_erase.mp (mem_erase.mp hu).2).2).1
  have hWsplit := bare_grade_spoke_split (G := G) (H := H) w
  have hWone : (H.filter (Bare G w)).card ≤ 1 := by
    change bareContacts G H w ≤ 1
    omega
  have hwU : u ∈ H.filter (Bare G w) := mem_filter.mpr ⟨huH,hwu⟩
  let P := T.filter (Bare G u)
  have hwP : w ∈ P := mem_filter.mpr ⟨hw,bare_flip_delta_five_cycle hwu⟩
  have hyu : ¬ Bare G y u := by
    intro hyu
    have hyP : y ∈ P := mem_filter.mpr ⟨hyT,bare_flip_delta_five_cycle hyu⟩
    have hp : 1 < P.card := one_lt_card.mpr ⟨w,hwP,y,hyP,hyw.symm⟩
    change P.card = 1 at huContact
    omega
  have hY (x : Fin 67) (hx : x ∈ R) : Bare G y x := (mem_filter.mp hx).2
  have hW (x : Fin 67) (hx : x ∈ R) : ¬ Bare G w x := by
    intro hwx
    have hxW : x ∈ H.filter (Bare G w) := mem_filter.mpr ⟨(mem_filter.mp hx).1,hwx⟩
    have he := card_le_one.mp hWone u hwU x hxW
    exact hyu (he ▸ hY x hx)
  have hOut (x : Fin 67) (hx : x ∈ R) : x ∈ H \ K := by
    have hyx := hY x hx
    have hxK : x ∉ K := by
      intro hxK
      exact hK (mem_inter.mp hyT).1 hxK hyx.1.ne hyx.1
    exact mem_sdiff.mpr ⟨(mem_filter.mp hx).1,hxK⟩
  have hCols := thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hDelta hz hzContact hu huContact
  obtain ⟨_,hVcontacts,_⟩ := thirteen_ten_grade_nine_root_low_anchors_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 (mem_sdiff.mp hv).2 hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hNotU (x : Fin 67) (hx : x ∈ R) : x ≠ u := by
    intro he; subst x; exact hyu (hY u hx)
  have hColumns (x : Fin 67) (hx : x ∈ R) : 2 ≤ bareContacts G T x := by
    by_cases hxv : x = v
    · subst x; change 2 ≤ bareContacts G (K ∩ H) v; omega
    have hxz : x ≠ z := by
      intro he
      have hzy : Bare G z y := bare_flip_delta_five_cycle (he ▸ hY x hx)
      have hyF : y ∈ T.filter (Bare G z) := mem_filter.mpr ⟨hyT,hzy⟩
      have hp : 0 < bareContacts G T z := card_pos.mpr ⟨y,hyF⟩
      change bareContacts G T z = 0 at hzContact
      omega
    have hxCols : x ∈ (((H \ K).erase v).erase z).erase u :=
      mem_erase.mpr ⟨hNotU x hx,mem_erase.mpr ⟨hxz,mem_erase.mpr ⟨hxv,hOut x hx⟩⟩⟩
    have hc := (hCols x hxCols).1
    change bareContacts G T x = 2 at hc
    omega
  obtain ⟨t,ht,r₁,hr₁,r₂,hr₂,hne,hy1,hy2,ht1,ht2⟩ :=
    thirteen_ten_four_columns_bare_four_cycle_round4 hWidth hw hyT hyw hR4 hY hW hColumns
  have htT := mem_of_mem_erase (mem_of_mem_erase ht)
  have htw := (mem_erase.mp (mem_of_mem_erase ht)).1
  have ht9 := hOther t htT htw
  have ht6 := hRest6 t ht
  have htPure := thirteen_ten_nine_six_pure hG hNo14 hAlpha hLow hGrade ht9 ht6
  exact ⟨t,ht,r₁,hOut r₁ hr₁,r₂,hOut r₂ hr₂,hNotU r₁ hr₁,hNotU r₂ hr₂,
    hne,hy1,hy2,ht1,ht2,ht9,ht6,htPure⟩

#print axioms thirteen_ten_delta_five_deficient_mate_actual_four_cycle_round4
end
end Erdos151.Order67.ElevenHighThirteen
