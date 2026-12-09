import Order67ThirteenHighThirteenPEightOmitted

/-!
# The `i = 6` branch at eight `P` highs is impossible

A selected exclusive low would give its omitted `P` neighbour a third bare
contact from the maximum set, contradicting the vanishing excess `E = 0`.  Hence
`e = 0`.  With `d = 48`, `F >= 40`, and `F₀ >= 8`, the master inequality gives
`F + F₀ + 48 <= 94`, contradicting `F + F₀ >= 48`.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

open Classical in
/-- No selected low is exclusive when all six selected highs lie in `P`. -/
theorem i_six_exclusive_selected_zero
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp8 : (eightTenHighs G H).card = 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi6 : (I ∩ eightTenHighs G H).card = 6) :
    ((exclusiveLowSet G H (eightTenHighs G H)) ∩ I).card = 0 := by
  classical
  let P := eightTenHighs G H
  have hPsubH : P ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hE0 := i_six_E_zero hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI hI13 hi6
  apply card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro x hx
  obtain ⟨hxExc, hxI⟩ := mem_inter.mp hx
  obtain ⟨hxNotH, p, hpP, hpx, huniq⟩ := mem_exclusiveLowSet.mp hxExc
  have hpP' : p ∈ P := hpP
  have hpNotI : p ∉ I := by
    intro hpI
    exact hI hpI hxI hpx.1.ne hpx.1
  have htwo := i_six_omitted_two hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI hi6 p
    (mem_sdiff.mpr ⟨hpP', hpNotI⟩)
  -- the two selected `P`-neighbours of `p`
  obtain ⟨a, b, hab, hfilt⟩ := Finset.card_eq_two.mp htwo
  have haFil : a ∈ (I ∩ P).filter (Bare G p) := by rw [hfilt]; simp
  have hbFil : b ∈ (I ∩ P).filter (Bare G p) := by rw [hfilt]; simp
  have haI : a ∈ I := (mem_inter.mp (mem_filter.mp haFil).1).1
  have hbI : b ∈ I := (mem_inter.mp (mem_filter.mp hbFil).1).1
  have haH : a ∈ H := hPsubH (mem_inter.mp (mem_filter.mp haFil).1).2
  have hbH : b ∈ H := hPsubH (mem_inter.mp (mem_filter.mp hbFil).1).2
  have haB : Bare G p a := (mem_filter.mp haFil).2
  have hbB : Bare G p b := (mem_filter.mp hbFil).2
  have hax : a ≠ x := fun h => hxNotH (h ▸ haH)
  have hbx : b ≠ x := fun h => hxNotH (h ▸ hbH)
  -- the three selected vertices `a, b, x` all contact `p`
  have hcnt : 3 ≤ bareContacts G I p := by
    have hsub : ({a, b, x} : Finset (Fin 67)) ⊆ I.filter (Bare G p) := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl | rfl
      · exact mem_filter.mpr ⟨haI, haB⟩
      · exact mem_filter.mpr ⟨hbI, hbB⟩
      · exact mem_filter.mpr ⟨hxI, hpx⟩
    have hc3 : ({a, b, x} : Finset (Fin 67)).card = 3 := by
      rw [card_insert_of_notMem (by simp [hab, hax]),
        card_insert_of_notMem (by simp [hbx]), card_singleton]
    have := card_le_card hsub
    change 3 ≤ (I.filter (Bare G p)).card
    rw [← hc3]
    exact this
  -- hence the excess at `p` is positive
  have hpU : p ∈ univ \ I := mem_sdiff.mpr ⟨mem_univ p, hpNotI⟩
  have hsingle : bareContacts G I p - 2 ≤ outsiderExcess G I :=
    single_le_sum (s := univ \ I) (f := fun y => bareContacts G I y - 2)
      (fun _ _ => Nat.zero_le _) hpU
  have : 1 ≤ outsiderExcess G I := by omega
  omega

#print axioms i_six_exclusive_selected_zero

open Classical in
/-- The `i = 6` branch is impossible at eight members of `P`. -/
theorem P_eight_not_select_six
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp8 : (eightTenHighs G H).card = 8)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hi6 : (I ∩ eightTenHighs G H).card = 6) : False := by
  classical
  let P := eightTenHighs G H
  have hw : (I ∩ H).card = 6 := P_eight_width_six hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI hI13
  have hF47 : (exclusiveLowSet G H P).card ≤ 47 :=
    le_trans (exclusive_lowSet_P_card_le_41 hG hNo14 hH hLow hSpokes hAlpha) (by norm_num)
  have hE0 := i_six_E_zero hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI hI13 hi6
  have he0 := i_six_exclusive_selected_zero hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI hI13 hi6
  have hd := i_six_d hG hNo14 hH hLow hSpokes hAlpha hQ hp8 hI hI13 hi6
  have hF0 := i_six_F0_ge hG hNo14 hH hLow hSpokes hAlpha hp8 hi6
  have hFge := P_eight_exclusive_ge_forty hG hNo14 hH hLow hSpokes hAlpha hQ hp8
  have hmaster := P_eight_master (G := G) (H := H) (I := I) hH hI hI13 hw hF47
  -- turn `e` and `E` into zero and `d` into `48`
  have he0' : ((exclusiveLowSet G H P) ∩ I).card = 0 := he0
  have hE0' : outsiderExcess G I = 0 := hE0
  omega

#print axioms P_eight_not_select_six

end Erdos151.Order67.ThirteenHighThirteen
