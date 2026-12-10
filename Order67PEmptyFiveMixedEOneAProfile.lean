import Order67PEmptyFiveTenSevenTerminal

/-! Exact type-A twelve profiles in the e=1 branch, in parent coordinates. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  omitted_of_positive_low_contacts)
open ManyHigh (bareRow bare_row_cut)
open Classical

/-- Each A-terminal chooses one active A in Q and two inactive A in F,
retains all three high spokes of its center, and has no off-root excess. -/
theorem noP_five_mixed_eone_A_rows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {z : Fin 67} {f : Fin 67 → Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hzU : z ∈ H.filter (fun y => spokes G H y = 8))
    (hz8 : bareDegree G z = 8) (hzZero : bareContacts G H z = 0)
    (hQX : ((H.filter fun y => spokes G H y = 8).erase z).image f ⊆
      H \ (H.filter fun y => spokes G H y = 8))
    (hLeaf : ∀ u ∈ (H.filter fun y => spokes G H y = 8).erase z,
      Bare G u (f u) ∧ H.filter (G.Adj u) = {f u})
    : ∀ a ∈ H, bareDegree G a = 10 → spokes G H a = 7 →
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧
      (J ∩ ((H.filter fun y => spokes G H y = 8).erase z).image f).card = 1 ∧
      (J ∩ ((H \ (H.filter fun y => spokes G H y = 8)) \
        ((H.filter fun y => spokes G H y = 8).erase z).image f)).card = 2 ∧
      (∀ x ∈ J ∩ (((H.filter fun y => spokes G H y = 8).erase z).image f ∪
        ((H \ (H.filter fun y => spokes G H y = 8)) \
          ((H.filter fun y => spokes G H y = 8).erase z).image f)),
        bareDegree G x = 10 ∧ spokes G H x = 7) ∧
      H.filter (Bare G a) ⊆ J ∧
      (∀ x ∈ H, x ∉ J → x ≠ a → bareContacts G J x ≤ 2) := by
  intro a ha ha10 ha7
  let U := H.filter fun y => spokes G H y = 8
  change z ∈ U at hzU
  let X := H \ U
  let L := U.erase z
  let Q := L.image f
  let F := X \ Q
  obtain ⟨J,_,hJ,hLoc,_,hn,ht,hk,hRet,hRaw,hKeep,hSlack⟩ :=
    noP_five_ten_seven_terminal_with_local hG hNo14 hH hLow hSpokes hAlpha hP hCount ha ha7 ha10
  let S := J ∩ H
  let V := J ∩ U
  let T := J ∩ X
  let N := H.filter (Bare G a)
  let B := ∑ x ∈ J, bareDegree G x
  let d := ∑ x ∈ S, (7 - spokes G H x)
  let Y := (H \ J).erase a
  let g := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  have hU5 : U.card = 5 := hCount
  have hVS : V ⊆ S := inter_subset_inter Subset.rfl (filter_subset _ _)
  have hST : S \ V = T := by ext x; simp [S,V,T,X,U]; tauto
  have hPart := card_sdiff_add_card_eq_card hVS
  rw [hST,show S.card = 7 from ht] at hPart
  have hL5 : (J \ H).card = 5 := by
    have h := card_sdiff_add_card_inter J H
    omega
  have hLSum : (∑ x ∈ J \ H, bareDegree G x) ≤ 25 := by
    have h := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => hLow x (mem_sdiff.mp hx).2)
    rwa [sum_const,smul_eq_mul,hL5] at h
  have hTGrade (x : Fin 67) (hx : x ∈ T) : bareDegree G x ≤ 10 :=
    noP_five_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount
      (mem_sdiff.mp (mem_inter.mp hx).2).1
  have hTSum := sum_le_sum hTGrade
  rw [sum_const,smul_eq_mul] at hTSum
  have hVSum (hzV : z ∈ V) :
      (∑ x ∈ V, bareDegree G x) ≤ 9 * (V.card - 1) + 8 := by
    have h := sum_le_sum (s := V.erase z) (g := fun _ => 9) (fun x hx =>
      let hxU := (mem_inter.mp (mem_of_mem_erase hx)).2
      noP_eight_spoke_grade_le_nine hG hNo14 hH hLow hSpokes hAlpha hP
        (mem_filter.mp hxU).1 (mem_filter.mp hxU).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hzV] at h
    have hh := sum_erase_add (s := V) (bareDegree G) hzV
    omega
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  have hSum' := sum_sdiff (f := bareDegree G) hVS
  rw [hST] at hSum'
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSum
  change 90 ≤ B at hRaw
  change V.card = 4 ∨ V.card = 5 at hk
  have hk4 : V.card = 4 := by
    refine hk.resolve_right ?_
    intro hk5
    have hCard : U.card ≤ V.card := by omega
    have he : V = U := eq_of_subset_of_card_le inter_subset_right hCard
    have h := hVSum (he.symm ▸ hzU)
    omega
  change d + bareRemainingExcess G H J a + (∑ y ∈ Y, g y) + 8 ≤ 2 * V.card at hSlack
  have haJ : a ∉ J := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) a)
  have haU : a ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hzJ : z ∈ J := by
    by_contra hnz
    have hza : z ≠ a := fun h => haU (h ▸ hzU)
    have hzY : z ∈ Y := mem_erase.mpr ⟨hza,mem_sdiff.mpr ⟨(mem_filter.mp hzU).1,hnz⟩⟩
    have hh := single_le_sum (s := Y) (f := g) (fun _ _ => Nat.zero_le _) hzY
    have hzCap : bareContacts G S z ≤ bareContacts G H z :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    have hgz : g z = 2 - bareContacts G S z - 1 := by simp [g,hzU]
    omega
  have hV35 : (∑ x ∈ V, bareDegree G x) ≤ 35 := by
    have hh := hVSum (mem_inter.mpr ⟨hzJ,hzU⟩)
    omega
  have hT3 : T.card = 3 := by omega
  have hT30 : 30 ≤ ∑ x ∈ T, bareDegree G x := by omega
  have hB90 : B ≤ 90 := by omega
  have hType (x : Fin 67) (hx : x ∈ T) : bareDegree G x = 10 ∧ spokes G H x = 7 := by
    have hh := sum_le_sum (s := T.erase x) (g := fun _ => 10)
      (fun y hy => hTGrade y (mem_of_mem_erase hy))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hT3] at hh
    have hsplit := sum_erase_add (s := T) (bareDegree G) hx
    have hCap := hTGrade x hx
    obtain ⟨hxJ,hxH,hxU⟩ := (mem_inter.mp hx).imp_right mem_sdiff.mp
    have hD := single_le_sum (s := S) (f := fun x => 7 - spokes G H x)
      (fun _ _ => Nat.zero_le _) (mem_inter.mpr ⟨hxJ,hxH⟩)
    change 7 - spokes G H x ≤ d at hD
    have hs := hSpokes x hxH
    have hn8 : spokes G H x ≠ 8 := fun h => hxU (mem_filter.mpr ⟨hxH,h⟩)
    exact ⟨by omega,by omega⟩
  obtain ⟨y,hyEq⟩ := card_eq_one.mp (show (U \ J).card = 1 by
    have hh := card_sdiff_add_card_inter U J
    rw [inter_comm U J,hU5,show (J ∩ U).card = 4 from hk4] at hh
    omega)
  obtain ⟨hyU,hyJ⟩ := mem_sdiff.mp (show y ∈ U \ J from hyEq.symm ▸ mem_singleton_self _)
  have hyL : y ∈ L := mem_erase.mpr ⟨fun h => hyJ (h.symm ▸ hzJ),hyU⟩
  have hya : y ≠ a := fun h => haU (h ▸ hyU)
  have hyY : y ∈ Y := mem_erase.mpr ⟨hya,mem_sdiff.mpr ⟨(mem_filter.mp hyU).1,hyJ⟩⟩
  have hyPos : 0 < bareContacts G S y := by
    have hh := single_le_sum (s := Y) (f := g) (fun _ _ => Nat.zero_le _) hyY
    have he : g y = 2 - bareContacts G S y - 1 := by simp [g,hyU]
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (S.filter (Bare G y)).card from hyPos)
  obtain ⟨⟨hxJ,hxH⟩,hyx⟩ := (mem_filter.mp hx).imp_left mem_inter.mp
  have hxOrd : x ∈ H.filter (G.Adj y) := mem_filter.mpr ⟨hxH,hyx.1⟩
  rw [(hLeaf y hyL).2] at hxOrd
  have hFyJ : f y ∈ J := (mem_singleton.mp hxOrd) ▸ hxJ
  have hJQ : J ∩ Q = {f y} := by
    ext p
    constructor
    · intro hp
      obtain ⟨hpJ,hpQ⟩ := mem_inter.mp hp
      obtain ⟨w,hw,rfl⟩ := mem_image.mp hpQ
      have hb := (hLeaf w hw).1.1
      have hwJ : w ∉ J := fun h => hJ h hpJ hb.ne hb
      have hwY : w ∈ U \ J := mem_sdiff.mpr ⟨(mem_erase.mp hw).2,hwJ⟩
      rw [hyEq] at hwY
      exact mem_singleton.mpr (congrArg f (mem_singleton.mp hwY))
    · intro hp
      rw [mem_singleton.mp hp]
      exact mem_inter.mpr ⟨hFyJ,mem_image.mpr ⟨y,hyL,rfl⟩⟩
  have hJF : (J ∩ F).card = 2 := by
    have hh := card_sdiff_add_card_inter T Q
    have hSplit : T \ Q = J ∩ F := by ext x; simp [T,F,and_assoc]
    have hBoth : T ∩ Q = J ∩ Q := by
      ext x
      simp only [T,mem_inter]
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,hQX h.2⟩,h.2⟩⟩
    rw [hSplit,hBoth,hJQ,card_singleton,hT3] at hh
    omega
  have hNKeep : N ⊆ J := fun v hv =>
    hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hv).2⟩,(mem_filter.mp hv).1⟩)
  have hN3 : N.card = 3 := by
    obtain ⟨hh,he⟩ := bare_row_cut (G := G) (H := H) a
    rw [he] at hh
    change N.card + spokes G H a = bareDegree G a at hh
    omega
  have hCenter : 8 ≤ bareContacts G J a := by
    have hh := card_sdiff_add_card_inter (J.filter (Bare G a)) H
    have he : J.filter (Bare G a) \ H = (J \ H).filter (Bare G a) := by ext x; simp; tauto
    rw [he] at hh
    change bareContacts G (J \ H) a + _ = bareContacts G J a at hh
    have hSub : N ⊆ (J.filter (Bare G a)) ∩ H := fun x hx =>
      mem_inter.mpr ⟨mem_filter.mpr ⟨hNKeep hx,(mem_filter.mp hx).2⟩,(mem_filter.mp hx).1⟩
    have h := card_le_card hSub
    omega
  have hEff : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLoc hn
  refine ⟨J,hJ,?_,hJF,?_,hNKeep,?_⟩
  · change (J ∩ Q).card = 1
    rw [hJQ,card_singleton]
  · intro x hx
    obtain ⟨hxJ,hxQF⟩ := mem_inter.mp hx
    have hxX : x ∈ X := (mem_union.mp hxQF).elim (fun h => hQX h) (fun h => (mem_sdiff.mp h).1)
    exact hType x (mem_inter.mpr ⟨hxJ,hxX⟩)
  · intro x _ hxJ hxa
    have hh := effective_sum_add_two_excess_le_bare_sum hJ haJ hxJ (Ne.symm hxa)
    change effective G J + (bareContacts G J a - 2) + (bareContacts G J x - 2) ≤ B at hh
    omega

#print axioms noP_five_mixed_eone_A_rows
end Erdos151.Order67.ThirteenHighThirteen
