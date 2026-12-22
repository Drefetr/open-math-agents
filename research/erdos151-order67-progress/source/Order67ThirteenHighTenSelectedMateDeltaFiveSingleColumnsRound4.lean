import Order67ThirteenHighTenSelectedMateResidualShortageRound4
import Order67ThirteenHighTenMAtMostTwoNoSelectedRootLowRound4
/-! Saturated shortage forbids low-anchor bare contacts at every unmarked high. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (spokeDeficit markedShortage)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v w z u : Fin 67} (hv : v ∈ H \ K) (hv6 : spokes G H v = 6)
    (hWidth : (K ∩ H).card = 5) (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hKeep8 : 8 ≤ bareContacts G K v) (hw : w ∈ K ∩ H) (hw8 : bareDegree G w = 8)
    (hDelta : (∑ x ∈ K ∩ H, (7 - spokes G H x)) = 5)
    (hz : z ∈ (H.filter (fun x => spokes G H x = 7)) \ K)
    (hzContact : bareContacts G (K ∩ H) z = 0)
    (hu : u ∈ ((H \ K).erase v).erase z)
    (huContact : bareContacts G (K ∩ H) u = 1) :
    ∀ x ∈ (((H \ K).erase v).erase z).erase u,
      bareContacts G (K ∩ H) x = 2 ∧ bareContacts G (K \ H) x = 0 := by
  let T := K ∩ H
  let R := (H \ K).erase v
  have hzH := (mem_filter.mp (mem_sdiff.mp hz).1).1
  have hz7 := (mem_filter.mp (mem_sdiff.mp hz).1).2
  have hzK := (mem_sdiff.mp hz).2
  have hzv : z ≠ v := by intro he; subst z; omega
  have hzR : z ∈ R := mem_erase.mpr ⟨hzv,mem_sdiff.mpr ⟨hzH,hzK⟩⟩
  have hResidual := thirteen_ten_selected_omitted_mark_residual_shortage_round4
    hG hNo14 hAlpha hLow hH hSpokes hK hK10 hv hv6 hWidth hKeep hz hzContact
  rw [hDelta] at hResidual
  change 5 + (∑ x ∈ R.erase z, (2 - bareContacts G T x)) ≤ 6 at hResidual
  have huR : u ∈ R.erase z := hu
  have hErase := sum_erase_add (s := R.erase z) (f := fun x => 2 - bareContacts G T x) huR
  change bareContacts G T u = 1 at huContact
  rw [huContact] at hErase
  have hLoc := ordinary_local_of_maximum_independent hK (hK10.trans hAlpha.symm)
  obtain ⟨_,_,hOthers,_,_⟩ := thirteen_ten_grade_nine_successor_zero_other_excess_round4
    hG hNo14 hLow hGrade hK hLoc hK10 (mem_sdiff.mp hv).2 hKeep8 (mem_inter.mp hw).1 (mem_inter.mp hw).2 hw8 hWidth
  intro x hx
  have hxRz := mem_of_mem_erase hx
  have hxR := mem_of_mem_erase hxRz
  have hxHout := (mem_erase.mp hxR).2
  have hxK := (mem_sdiff.mp hxHout).2
  have hxv := (mem_erase.mp hxR).1
  have hZero := single_le_sum (s := (R.erase z).erase u) (f := fun x => 2 - bareContacts G T x)
    (fun _ _ => Nat.zero_le _) hx
  have hAtLeast : 2 ≤ bareContacts G T x := by omega
  have hAtMost := hOthers x hxK hxv
  let P := K.filter (Bare G x)
  let Q := T.filter (Bare G x)
  let L := (K \ H).filter (Bare G x)
  have hQsub : Q ⊆ P := by
    intro a ha
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  have hPq : P \ Q = L := by
    ext a
    simp only [P,Q,L,T,mem_sdiff,mem_filter,mem_inter]
    tauto
  have hInter : P ∩ Q = Q := inter_eq_right.mpr hQsub
  have hPart := card_sdiff_add_card_inter P Q
  rw [hPq,hInter] at hPart
  change bareContacts G (K \ H) x + bareContacts G T x = bareContacts G K x at hPart
  change bareContacts G T x = 2 ∧ bareContacts G (K \ H) x = 0
  exact ⟨by omega,by omega⟩
#print axioms thirteen_ten_selected_delta_five_single_mate_other_highs_exact_round4
end
end Erdos151.Order67.ElevenHighThirteen
