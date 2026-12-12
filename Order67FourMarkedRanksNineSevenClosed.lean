import Order67FourMarkedRanksFoundation
import Order67FiveMarkedRanksBudget
import Order67FourMarkedRanksNineSevenTerminal

/-! A high with no bare high edges forces the (9,7) neighborhood to stay in that profile. -/

namespace Erdos151.Order67.FourMarkedRanks

open ThirteenHighThirteen FiveMarkedRanks
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows effective)
open ManyHigh (bareRow bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw
  bare_row_card bare_row_independent omitted_of_positive_low_contacts)

open Classical in
theorem four_isolated_nine_seven_closed
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 12 ∨ G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 4)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → ∀ v ∈ H, ¬ G.Adj u v)
    (hGrade : ∀ a ∈ H, bareDegree G a ≤ 9)
    {p : Fin 67} (hp : p ∈ H) (hp7 : bareDegree G p = 7) (hp0 : bareContacts G H p = 0)
    {a : Fin 67} (ha : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7) :
    ∀ w ∈ H, Bare G a w → bareDegree G w = 9 ∧ spokes G H w = 7 := by
  obtain ⟨J,hJ,hLoc,haJ,hn,ht,hr,hKeep,hk,hd,hB⟩ :=
    four_isolated_nine_seven_terminal hG hNo14 hH hLow hSpokes hAlpha hP hCount hIso ha ha7 ha9
  let U := H.filter fun y => spokes G H y = 8
  let S := J ∩ H
  let k := (J ∩ U).card
  let d := ∑ x ∈ S, (7 - spokes G H x)
  let B := ∑ x ∈ J, bareDegree G x
  have hU4 : U.card = 4 := hCount
  change k = 4 at hk
  change S.card = 8 at ht
  change 88 ≤ B at hB
  have hEach (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x + (if x ∈ U then 1 else 0) ≤ 9 := by
    have hxH := (mem_inter.mp hx).2
    by_cases hxU : x ∈ U
    · have hx8 : spokes G H x = 8 := (mem_filter.mp hxU).2
      have he : H.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun y hy =>
        hIso x hxH hx8 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
      have hZero : bareContacts G H x = 0 := congrArg card he
      obtain ⟨hc,hce⟩ := bare_row_cut (G := G) (H := H) x
      rw [if_pos hxU]
      omega
    · simpa [hxU] using hGrade x hxH
  have hSel : S.filter (fun x => x ∈ U) = J ∩ U := by
    ext x
    simp only [S,U,mem_filter,mem_inter]
    tauto
  have hSum := sum_le_sum hEach
  rw [sum_add_distrib,←sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one] at hSum
  change (∑ x ∈ S, bareDegree G x) + k ≤ S.card * 9 at hSum
  have hL := sum_le_sum (s := J \ H) (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hL
  have hSplit := sum_sdiff (f := bareDegree G) (show S ⊆ J from inter_subset_left)
  change (∑ x ∈ J \ (J ∩ H), bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hSplit
  rw [sdiff_inter_self_left] at hSplit
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hEq : (∑ x ∈ S, (bareDegree G x + if x ∈ U then 1 else 0)) = ∑ _x ∈ S, 9 := by
    rw [sum_add_distrib,←sum_filter,hSel,sum_const,sum_const,smul_eq_mul,smul_eq_mul,mul_one]
    change (∑ x ∈ S, bareDegree G x) + k = S.card * 9
    omega
  have hExact := (sum_eq_sum_iff_of_le hEach).mp hEq
  have hpJ : p ∉ J := by
    intro h
    have hh := hExact p (mem_inter.mpr ⟨h,hp⟩)
    split at hh <;> omega
  have hpU : p ∉ U := by
    intro h
    have hUI : J ∩ U = U := eq_of_subset_of_card_le inter_subset_right (by change U.card ≤ k; omega)
    exact hpJ (mem_inter.mp (hUI.symm ▸ h)).1
  have hpa : p ≠ a := by rintro rfl; omega
  let W := (H \ J).erase a
  let short (x : Fin 67) := 2 - bareContacts G S x - (if x ∈ U then 1 else 0)
  have hpW : p ∈ W := mem_erase.mpr ⟨hpa,mem_sdiff.mpr ⟨hp,hpJ⟩⟩
  have hpShort : short p = 2 := by
    have hLe : bareContacts G S p ≤ bareContacts G H p :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    have hZero : bareContacts G S p = 0 := by omega
    simp [short,hpU,hZero]
  have hShort := single_le_sum (s := W) (f := short) (fun _ _ => Nat.zero_le _) hpW
  rw [hpShort] at hShort
  have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLoc hn
  have hm := marked_budget_with_shortages hG hNo14 hH hLow hSpokes hAlpha hP hJ ha haJ hf
  change 84 + U.card + bareContacts G (J \ H) a + d + bareRemainingExcess G H J a + (∑ x ∈ W, short x) ≤
    5 * J.card + 26 + (if spokes G H a = 8 then 1 else 0) + 2 * k at hm
  rw [hU4,if_neg (by omega : spokes G H a ≠ 8)] at hm
  have hD0 : d = 0 := by omega
  intro w hw haw
  have hwJ := hKeep (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ w,haw⟩,hw⟩)
  have hwS : w ∈ S := mem_inter.mpr ⟨hwJ,hw⟩
  have hwU : w ∉ U := fun h => hIso w hw (mem_filter.mp h).2 a ha haw.1.symm
  have hb := hExact w hwS
  rw [if_neg hwU,add_zero] at hb
  have hs := hSpokes w hw
  have hn8 : spokes G H w ≠ 8 := fun h => hwU (mem_filter.mpr ⟨hw,h⟩)
  have hh := single_le_sum (s := S) (f := fun x => 7 - spokes G H x) (fun _ _ => Nat.zero_le _) hwS
  change 7 - spokes G H w ≤ d at hh
  exact ⟨hb,by omega⟩

#print axioms four_isolated_nine_seven_closed
end Erdos151.Order67.FourMarkedRanks
