import Order67PEmptySixIsolatedTwoCenterCrossing

/-! Exact near-terminal profile when five spokes leave two possible centers. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs effective_add_center_excess_le_raw)

open Classical in
theorem noP_six_isolated_two_center_near_terminal
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u v : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 6)
    (hIso : ∀ x ∈ H, spokes G H x = 8 → ∀ y ∈ H, ¬ G.Adj x y)
    (hv : v ∈ H) (hv10 : bareDegree G v = 10) (hv5 : spokes G H v = 5)
    (hu : u ∈ H) (hu8 : spokes G H u = 8) (huJ : u ∉ J)
    (hJ : G.IsIndepSet J) (hLocal : OrdinaryLocal G J) (hn : 9 ≤ J.card)
    (ht : (J ∩ H).card + 16 ≤ 2 * J.card) (hr : 16 ≤ J.card + bareContacts G (J \ H) u) :
    J.card = 11 ∧ (J ∩ H).card = 6 ∧
      ∃ w ∈ J ∩ H, w ≠ v ∧ bareDegree G w = 10 ∧ 4 ≤ spokes G H w ∧
        (∀ x ∈ J ∩ H, x ≠ v → x ≠ w → spokes G H x = 8) := by
  have hvJ := noP_six_isolated_two_center_near_selects_center hG hNo14 hH hLow hSpokes hAlpha hP
    hCount hIso hv hv10 hv5 hu hu8 huJ hJ hLocal hn ht hr
  let U := H.filter fun x => spokes G H x = 8
  let X := H \ U
  let L := H.filter (Bare G v)
  let S := J ∩ H
  obtain ⟨w,hw,hX,_,_,_,_,_⟩ := noP_six_isolated_two_centers hH hCount hSpokes hIso hv hv10 hv5
  change w ∈ X.erase v at hw
  change X = insert v (insert w L) at hX
  have hwv := (mem_erase.mp hw).1
  have hwH := (mem_sdiff.mp (mem_of_mem_erase hw)).1
  have hOnly (x : Fin 67) (hx : x ∈ S) (hxv : x ≠ v) (hxw : x ≠ w) : x ∈ U := by
    by_contra hxU
    have hxX : x ∈ X := mem_sdiff.mpr ⟨(mem_inter.mp hx).2,hxU⟩
    rw [hX] at hxX
    have hxL : x ∈ L := by simpa [hxv,hxw] using hxX
    exact hJ hvJ (mem_inter.mp hx).1 (Ne.symm hxv) (mem_filter.mp hxL).2.1
  have hSub : S ⊆ insert v (insert w (U.erase u)) := by
    intro x hx
    by_cases hxv : x = v
    · simp [hxv]
    by_cases hxw : x = w
    · simp [hxw]
    exact mem_insert_of_mem (mem_insert_of_mem (mem_erase.mpr
      ⟨fun he => huJ (he ▸ (mem_inter.mp hx).1),hOnly x hx hxv hxw⟩))
  have hU5 : (U.erase u).card = 5 := by
    rw [card_erase_of_mem (mem_filter.mpr ⟨hu,hu8⟩),show U.card = 6 from hCount]
  have hWidth : S.card ≤ 7 := by
    have h₁ := card_le_card hSub
    have h₂ := card_insert_le v (insert w (U.erase u))
    have h₃ := card_insert_le w (U.erase u)
    omega
  have hWeighted (x : Fin 67) (hx : x ∈ S) :
      bareDegree G x ≤ 8 + (if x = v then 2 else 0) +
        (if x = w then bareDegree G w - 8 else 0) := by
    by_cases hxv : x = v
    · subst x
      simp [hv10]
    by_cases hxw : x = w
    · subst x
      simp [hwv] <;> omega
    have hxU := hOnly x hx hxv hxw
    obtain ⟨_,hsp⟩ := mem_filter.mp hxU
    have ⟨_,hc⟩ := bare_row_cut (G := G) (H := H) x
    have hZero : bareContacts G H x = 0 := by
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro y hy
      exact hIso x (mem_inter.mp hx).2 hsp y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1
    simp [hxv,hxw]
    omega
  have hHi := sum_le_sum (s := S) hWeighted
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_ite_eq'] at hHi
  have hvS : v ∈ S := mem_inter.mpr ⟨hvJ,hv⟩
  rw [if_pos hvS] at hHi
  have hw10 := noP_six_bare_grade_le_ten hG hNo14 hH hLow hSpokes hAlpha hP hCount hwH
  let bonus := if w ∈ S then bareDegree G w - 8 else 0
  change (∑ x ∈ S, bareDegree G x) ≤ S.card * 8 + 2 + bonus at hHi
  have hBonus : bonus ≤ 2 := by dsimp [bonus]; split <;> omega
  have hSumL := sum_le_sum (s := J \ H) fun x hx => hLow x (mem_sdiff.mp hx).2
  rw [sum_const,smul_eq_mul] at hSumL
  have hPart := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hPart
  have hRaw := sum_sdiff (f := bareDegree G) (show J ∩ H ⊆ J from inter_subset_left)
  rw [sdiff_inter_self_left] at hRaw
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) =
    ∑ x ∈ J, bareDegree G x at hRaw
  have hEx := effective_add_center_excess_le_raw (H := (∅ : Finset (Fin 67))) hJ huJ
  simp only [sdiff_empty] at hEx
  change effective G J + (bareContacts G J u - 2) ≤ ∑ x ∈ J, bareDegree G x at hEx
  have hMono : bareContacts G (J \ H) u ≤ bareContacts G J u :=
    card_le_card (filter_subset_filter _ sdiff_subset)
  have hTop := hJ.card_le_indepNum.trans_eq hAlpha
  change S.card + 16 ≤ 2 * J.card at ht
  have hRank : J.card = 9 ∨ J.card = 10 ∨ J.card = 11 ∨ J.card = 12 ∨ J.card = 13 := by omega
  rcases hRank with h | h | h | h | h
  · have hf : 52 ≤ effective G J := effective_floor_at_local_nine hG hNo14 hJ hLocal h
    omega
  · have hf : 63 ≤ effective G J := effective_floor_at_local_ten hG hNo14 hJ hLocal h
    omega
  · have hf : 74 ≤ effective G J := effective_floor_at_local_eleven hG hNo14 hJ hLocal h
    have ht6 : S.card = 6 := by omega
    have hb2 : bonus = 2 := by omega
    have hwS : w ∈ S := by by_contra hn; simp [bonus,hn] at hb2
    have hw10' : bareDegree G w = 10 := by simp [bonus,hwS] at hb2; omega
    have ⟨_,hc⟩ := bare_row_cut (G := G) (H := H) w
    have hNbr : (H.filter (Bare G w)) ⊆ X.erase w := by
      intro y hy
      obtain ⟨hyH,hwy⟩ := mem_filter.mp hy
      exact mem_erase.mpr ⟨hwy.1.ne.symm,mem_sdiff.mpr ⟨hyH,fun hyU =>
        hIso y hyH (mem_filter.mp hyU).2 w hwH hwy.1.symm⟩⟩
    have hX7 : X.card = 7 := by
      dsimp [X]
      rw [card_sdiff_of_subset (filter_subset _ _),hH,show U.card = 6 from hCount]
    have hCap := card_le_card hNbr
    rw [card_erase_of_mem (mem_of_mem_erase hw),hX7] at hCap
    change bareContacts G H w ≤ 7 - 1 at hCap
    exact ⟨h,ht6,w,hwS,hwv,hw10',by omega,fun x hx hxv hxw => (mem_filter.mp (hOnly x hx hxv hxw)).2⟩
  · have hf : 84 ≤ effective G J := effective_floor_at_local_twelve hG hNo14 hJ hLocal h
    omega
  · have hf : 95 ≤ effective G J := effective_floor_at_independent_thirteen hNo14 hJ h
    omega

#print axioms noP_six_isolated_two_center_near_terminal
end Erdos151.Order67.ThirteenHighThirteen
