import Order67ThirteenHighTenSelectedMateDeltaSixActualFourCycleRound4
import Order67ThirteenHighTenSelectedMateDeltaSixFourRowRound4
import Order67ThirteenHighTenSelectedMateFourSpokePrivateCapacityRound4
/-! When the four-spoke selected high misses the root, its cycle partner is root-bare and saturated. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
private theorem flip_bare_root_cycle {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨q,hqb,hqa⟩ => h.2 ⟨q,hqa,hqb⟩⟩

open Classical in
theorem thirteen_ten_delta_six_four_spoke_root_missing_saturated_cycle_round4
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
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 6)
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ H \ K) (hwu : Bare G w u) (huv : u ≠ v)
    (hy : y ∈ K ∩ H) (hyw : y ≠ w) (hy9 : bareDegree G y = 9)
    (hy4 : spokes G H y = 4) (hyu : Bare G y u) (hNoVY : ¬ G.Adj v y) :
    ∃ t ∈ ((K ∩ H).erase w).erase y, ∃ r₁ ∈ H \ K, ∃ r₂ ∈ H \ K,
      r₁ ≠ u ∧ r₂ ≠ u ∧ r₁ ≠ r₂ ∧ r₁ ≠ v ∧ r₂ ≠ v ∧
      Bare G y r₁ ∧ Bare G y r₂ ∧ Bare G t r₁ ∧ Bare G t r₂ ∧
      Bare G v t ∧ bareDegree G t = 9 ∧ spokes G H t = 6 ∧
      bareContacts G H t = 3 ∧
      3 ≤ (((univ \ H).filter (Bare G y)).filter
        (fun x => ∃ a ∈ K, a ≠ y ∧ a ≠ t ∧ G.Adj x a)).card := by
  let T := K ∩ H
  let S := (T.erase w).erase y
  have hyTw : y ∈ T.erase w := mem_erase.mpr ⟨hyw,hy⟩
  have hS3 : S.card = 3 := by
    change ((T.erase w).erase y).card = 3
    rw [card_erase_of_mem hyTw,card_erase_of_mem hw]
    change (K ∩ H).card - 1 - 1 = 3
    omega
  have hWsplit := bare_grade_spoke_split (G := G) (H := H) w
  have hWone : (H.filter (Bare G w)).card ≤ 1 := by
    change bareContacts G H w ≤ 1
    omega
  have huF : u ∈ H.filter (Bare G w) := mem_filter.mpr ⟨(mem_sdiff.mp hu).1,hwu⟩
  have hNoVW : ¬ Bare G v w := by
    intro hvw
    have hvF : v ∈ H.filter (Bare G w) := mem_filter.mpr ⟨(mem_sdiff.mp hv).1,flip_bare_root_cycle hvw⟩
    have he := card_le_one.mp hWone u huF v hvF
    exact huv he
  obtain ⟨_,hVcontacts,_⟩ := thirteen_ten_grade_nine_root_low_anchors_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 (mem_sdiff.mp hv).2 hKeep8 hKeep
      (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  have hSub : T.filter (Bare G v) ⊆ S := by
    intro x hx
    have hxT := (mem_filter.mp hx).1
    have hvx := (mem_filter.mp hx).2
    have hxw : x ≠ w := by intro he; subst x; exact hNoVW hvx
    have hxy : x ≠ y := by intro he; subst x; exact hNoVY hvx.1
    exact mem_erase.mpr ⟨hxy,mem_erase.mpr ⟨hxw,hxT⟩⟩
  have hFilterEq : T.filter (Bare G v) = S := by
    apply eq_of_subset_of_card_le hSub
    change S.card ≤ bareContacts G T v
    change bareContacts G T v = 3 at hVcontacts
    omega
  obtain ⟨t,ht,r₁,hr₁,r₂,hr₂,hr₁u,hr₂u,hrne,hy1,hy2,ht1,ht2⟩ :=
    thirteen_ten_selected_delta_six_four_spoke_actual_cycle_round4
      hG hNo14 hAlpha hLow hGrade hH hSpokes hK hK10 hv hv6 hWidth hKeep hKeep8 hw hw8 hw7 hDelta hz hzContact hu hwu hy hyw hy9 hy4 hyu
  have hvt : Bare G v t := by
    have htF : t ∈ T.filter (Bare G v) := hFilterEq.symm ▸ ht
    exact (mem_filter.mp htF).2
  have htT := mem_of_mem_erase (mem_of_mem_erase ht)
  have htw := (mem_erase.mp (mem_of_mem_erase ht)).1
  have hty := (mem_erase.mp ht).1
  have ht9 := hOther t htT htw
  have ht6 := (thirteen_ten_selected_delta_six_four_spoke_residual_round4
    hG hNo14 hAlpha hLow hGrade hSpokes hWidth hw hw7 hOther hDelta hy hyw).2.2 hy4 t ht
  have htSplit := bare_grade_spoke_split (G := G) (H := H) t
  have ht3 : bareContacts G H t = 3 := by omega
  have hr₁v : r₁ ≠ v := by
    intro he; subst r₁; exact hNoVY hy1.1.symm
  have hr₂v : r₂ ≠ v := by
    intro he; subst r₂; exact hNoVY hy2.1.symm
  have hCross := thirteen_ten_four_low_spokes_meet_other_old_anchors_round4
    hG hNo14 hAlpha hLow hGrade hK hK10 hWidth hy htT hty.symm hy4
  exact ⟨t,ht,r₁,hr₁,r₂,hr₂,hr₁u,hr₂u,hrne,hr₁v,hr₂v,hy1,hy2,ht1,ht2,hvt,ht9,ht6,ht3,hCross⟩

#print axioms thirteen_ten_delta_six_four_spoke_root_missing_saturated_cycle_round4
end
end Erdos151.Order67.ElevenHighThirteen
