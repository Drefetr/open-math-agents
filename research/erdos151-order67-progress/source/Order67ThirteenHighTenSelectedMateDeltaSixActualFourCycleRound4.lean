import Order67ThirteenHighTenSelectedMateDeltaSixFourCycleRound4
import Order67ThirteenHighTenSelectedMateDeltaSixFourRowRound4
/-! The actual grade-nine four-spoke selected vertex lies on a bare four-cycle. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem bare_flip_actual_cycle {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩

open Classical in
theorem thirteen_ten_selected_delta_six_four_spoke_actual_cycle_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u y : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H)
    (hw8 : bareDegree G w = 8) (hw7 : spokes G H w = 7)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 6)
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ H \ K) (hwu : Bare G w u)
    (hy : y ∈ K ∩ H) (hyw : y ≠ w) (hy9 : bareDegree G y = 9)
    (hy4 : spokes G H y = 4) (hyu : Bare G y u) :
    ∃ t ∈ ((K ∩ H).erase w).erase y, ∃ r₁ ∈ H \ K, ∃ r₂ ∈ H \ K,
      r₁ ≠ u ∧ r₂ ≠ u ∧ r₁ ≠ r₂ ∧ Bare G y r₁ ∧ Bare G y r₂ ∧
        Bare G t r₁ ∧ Bare G t r₂ := by
  let T := K ∩ H
  let B := H.filter (Bare G y)
  let R := B.erase u
  have hYsplit := bare_grade_spoke_split (G := G) (H := H) y
  have hB5 : B.card = 5 := by
    change bareContacts G H y = 5
    omega
  have huB : u ∈ B := mem_filter.mpr ⟨(mem_sdiff.mp hu).1,hyu⟩
  have hR4 : R.card = 4 := by
    change (B.erase u).card = 4
    rw [card_erase_of_mem huB,hB5]
  have hWsplit := bare_grade_spoke_split (G := G) (H := H) w
  have hWone : (H.filter (Bare G w)).card ≤ 1 := by
    change bareContacts G H w ≤ 1
    omega
  have hwU : u ∈ H.filter (Bare G w) := mem_filter.mpr ⟨(mem_sdiff.mp hu).1,hwu⟩
  have hY (x : Fin 67) (hx : x ∈ R) : Bare G y x :=
    (mem_filter.mp (mem_erase.mp hx).2).2
  have hW (x : Fin 67) (hx : x ∈ R) : ¬ Bare G w x := by
    intro hwx
    have hxH := (mem_filter.mp (mem_erase.mp hx).2).1
    have hxW : x ∈ H.filter (Bare G w) := mem_filter.mpr ⟨hxH,hwx⟩
    have he := card_le_one.mp hWone u hwU x hxW
    exact (mem_erase.mp hx).1 he.symm
  have hOut (x : Fin 67) (hx : x ∈ R) : x ∈ H \ K := by
    have hxH := (mem_filter.mp (mem_erase.mp hx).2).1
    have hyx := hY x hx
    have hxK : x ∉ K := by
      intro hxK
      exact hK (mem_inter.mp hy).1 hxK hyx.1.ne hyx.1
    exact mem_sdiff.mpr ⟨hxH,hxK⟩
  have hCols := thirteen_ten_selected_delta_six_other_highs_exact_contacts_round4
    hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hDelta hz hzContact
  obtain ⟨_,hVcontacts,_⟩ := thirteen_ten_grade_nine_root_low_anchors_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 (mem_sdiff.mp hv).2 hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hColumns (x : Fin 67) (hx : x ∈ R) : 2 ≤ bareContacts G T x := by
    by_cases hxv : x = v
    · subst x; change 2 ≤ bareContacts G (K ∩ H) v; omega
    have hxz : x ≠ z := by
      intro he
      have hzy : Bare G z y := bare_flip_actual_cycle (he ▸ hY x hx)
      have hyF : y ∈ T.filter (Bare G z) := mem_filter.mpr ⟨hy,hzy⟩
      have hp : 0 < bareContacts G T z := card_pos.mpr ⟨y,hyF⟩
      change bareContacts G T z = 0 at hzContact
      omega
    have hxCols : x ∈ ((H \ K).erase v).erase z :=
      mem_erase.mpr ⟨hxz,mem_erase.mpr ⟨hxv,hOut x hx⟩⟩
    have hc := (hCols x hxCols).1
    change bareContacts G T x = 2 at hc
    change 2 ≤ bareContacts G T x
    omega
  obtain ⟨t,ht,r₁,hr₁,r₂,hr₂,hne,hy1,hy2,ht1,ht2⟩ :=
    thirteen_ten_four_columns_bare_four_cycle_round4 hWidth hw hy hyw hR4 hY hW hColumns
  exact ⟨t,ht,r₁,hOut r₁ hr₁,r₂,hOut r₂ hr₂,(mem_erase.mp hr₁).1,
    (mem_erase.mp hr₂).1,hne,hy1,hy2,ht1,ht2⟩

#print axioms thirteen_ten_selected_delta_six_four_spoke_actual_cycle_round4
end
end Erdos151.Order67.ElevenHighThirteen
