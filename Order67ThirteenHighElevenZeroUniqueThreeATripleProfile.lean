import Order67ThirteenHighElevenZeroUniqueFourHasTriple
import Order67ThirteenHighElevenZeroUniqueThreeExteriorNoD

/-! The exterior triple from an old nine-seven spoke at the unique three-spoke hub. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)

open Classical in
theorem rank_eleven_zero_unique_three_old_A_exterior_profile
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p a : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hZero : (isolates G H).card = 0)
    (hpH : p ∈ H) (hp11 : bareDegree G p = 11) (hp3 : spokes G H p = 3)
    (hUnique : ∀ x ∈ H, x ≠ p → bareDegree G x ≤ 10)
    (ha : a ∈ H.filter (Bare G p)) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    let W := H \ insert p (H.filter (Bare G p))
    ∃ U ⊆ W, G.IsIndepSet U ∧ U.card = 3 ∧
      ∃ q ∈ U, bareDegree G q = 10 ∧ 4 ≤ spokes G H q ∧ spokes G H q ≤ 5 ∧
        (∀ x ∈ U.erase q, bareDegree G x = 9) ∧ ∃ x ∈ U.erase q, spokes G H x = 7 := by
  intro W
  let S := H.filter (Bare G p)
  obtain ⟨haH,hpa⟩ := mem_filter.mp ha
  have hap : Bare G a p := ⟨hpa.1.symm,fun ⟨x,hxa,hxp⟩ => hpa.2 ⟨x,hxp,hxa⟩⟩
  obtain ⟨J,hJ,hStep⟩ := rank_eleven_unique_grade_eleven_nine_seven_has_step c hp11 ha9 ha7 hUnique
  obtain ⟨_,_,hU3,hSub,hSum,hDef⟩ :=
    rank_eleven_zero_unique_grade_eleven_nine_seven_successor_profile
      c hH hAlpha hZero haH ha9 ha7 hpH hp11 (by omega) hap hUnique hJ hStep
  let U := (J ∩ H).erase p
  let d := fun x : Fin 67 => 7 - spokes G H x
  change U.card = 3 at hU3
  change U ⊆ W at hSub
  change 28 ≤ ∑ x ∈ U, bareDegree G x at hSum
  change (∑ x ∈ U, d x) ≤ spokes G H p at hDef
  have hUInd : G.IsIndepSet U := by
    intro x hx y hy
    exact hJ (mem_inter.mp (mem_of_mem_erase hx)).1 (mem_inter.mp (mem_of_mem_erase hy)).1
  have hW4 : W.card = 4 := by
    have hS8 : S.card = 8 := by
      obtain ⟨h,hr⟩ := bare_row_cut (G := G) (H := H) p
      rw [hr] at h
      change S.card + spokes G H p = bareDegree G p at h
      omega
    have hpS : p ∉ S := fun h => (mem_filter.mp h).2.1.ne rfl
    have hPart : insert p S ⊆ H := insert_subset hpH (filter_subset _ _)
    change (H \ insert p S).card = 4
    rw [card_sdiff_of_subset hPart,card_insert_of_notMem hpS,hS8,hH]
  have hRest : (W \ U).card = 1 := by rw [card_sdiff_of_subset hSub,hW4,hU3]
  have hCap (x : Fin 67) (hx : x ∈ U) : bareDegree G x ≤ 10 := by
    obtain ⟨hxH,hOut⟩ := mem_sdiff.mp (hSub hx)
    exact hUnique x hxH (fun he => hOut (he ▸ mem_insert_self _ _))
  have hCost (x : Fin 67) (hx : x ∈ U) (hx10 : bareDegree G x = 10) : 2 ≤ d x := by
    have hxW := hSub hx
    have hxH := (mem_sdiff.mp hxW).1
    have hRaw := rank_eleven_pointwise_raw_deficit_cap c hH hAlpha hxH
    have hNot6 : spokes G H x ≠ 6 := by
      intro hx6
      have hNotP : ¬ Bare G x p := by
        intro hb
        have hRev : Bare G p x := ⟨hb.1.symm,fun ⟨z,hzp,hzx⟩ => hb.2 ⟨z,hzx,hzp⟩⟩
        exact (mem_sdiff.mp hxW).2 (mem_insert_of_mem (mem_filter.mpr ⟨hxH,hRev⟩))
      have hNbr : H.filter (Bare G x) ⊆ S.filter (Bare G x) ∪ (W \ U) := by
        intro y hy
        obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
        by_cases hyS : y ∈ S
        · exact mem_union_left _ (mem_filter.mpr ⟨hyS,hxy⟩)
        · have hyp : y ≠ p := fun he => hNotP (he ▸ hxy)
          have hyW : y ∈ W := mem_sdiff.mpr ⟨hyH,fun h => (mem_insert.mp h).elim hyp hyS⟩
          exact mem_union_right _ (mem_sdiff.mpr ⟨hyW,fun hyU => hUInd hx hyU hxy.1.ne hxy.1⟩)
      have h := (card_le_card hNbr).trans (card_union_le _ _)
      change bareContacts G H x ≤ bareContacts G S x + (W \ U).card at h
      obtain ⟨hCut,hRow⟩ := bare_row_cut (G := G) (H := H) x
      rw [hRow] at hCut
      have hOld : 3 ≤ bareContacts G S x := by omega
      exact rank_eleven_zero_unique_hub_three_old_contacts_no_D
        c hH hAlpha hZero hpH hp11 hUnique hxW hx10 hOld hx6
    dsimp [d]
    omega
  obtain ⟨q,hq,hq10⟩ : ∃ q ∈ U, bareDegree G q = 10 := by
    by_contra! hn
    have h := sum_le_sum (s := U) (f := bareDegree G) (g := fun _ => 9)
      (fun x hx => by have := hCap x hx; have := hn x hx; omega)
    rw [sum_const,smul_eq_mul,hU3] at h
    omega
  let V := U.erase q
  have hV2 : V.card = 2 := by change (U.erase q).card = 2; rw [card_erase_of_mem hq,hU3]
  have hDq := hCost q hq hq10
  have hDSplit := sum_erase_add U d hq
  change (∑ x ∈ V, d x) + d q = _ at hDSplit
  have hDV : (∑ x ∈ V, d x) ≤ 1 := by omega
  have hqSp : 4 ≤ spokes G H q ∧ spokes G H q ≤ 5 := by
    have hqUpper : d q ≤ 3 := by omega
    dsimp [d] at hDq hqUpper
    omega
  have hVCap : ∀ x ∈ V, bareDegree G x ≤ 9 := by
    intro x hx
    have hxU := mem_of_mem_erase hx
    by_contra! h
    have hxCap := hCap x hxU
    have hxCost := hCost x hxU (by omega)
    have h := single_le_sum (s := V) (f := d) (fun _ _ => Nat.zero_le _) hx
    omega
  have hVSum := sum_erase_add U (bareDegree G) hq
  change (∑ x ∈ V, bareDegree G x) + bareDegree G q = _ at hVSum
  have hV9 : ∀ x ∈ V, bareDegree G x = 9 := by
    intro x hx
    by_contra! h
    have h := sum_lt_sum hVCap ⟨x,hx,by have := hVCap x hx; omega⟩
    rw [sum_const,smul_eq_mul,hV2] at h
    omega
  have hA : ∃ x ∈ V, spokes G H x = 7 := by
    by_contra! hn
    have h := sum_le_sum (s := V) (f := fun _ => 1) (g := d) (fun x hx => by
      have hxH := (mem_sdiff.mp (hSub (mem_of_mem_erase hx))).1
      have hCap := c.spokesCap x hxH
      have hNe8 : spokes G H x ≠ 8 := by
        intro he
        have hxI : x ∈ isolates G H := mem_filter.mpr ⟨hxH,he⟩
        have := card_pos.mpr ⟨x,hxI⟩
        omega
      have hNe7 := hn x hx
      dsimp [d]
      omega)
    rw [sum_const,smul_eq_mul,hV2] at h
    omega
  exact ⟨U,hSub,hUInd,hU3,q,hq,hq10,hqSp.1,hqSp.2,hV9,hA⟩

#print axioms rank_eleven_zero_unique_three_old_A_exterior_profile
end Erdos151.Order67
