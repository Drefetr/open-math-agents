import Order67ThirteenHighThirteenPSevenSupport
import Order67ThirteenHighThirteenPSevenCount

/-! The omitted-low slice of the seven-P outsider-excess budget. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (spokes)
open Erdos151.Order67.ManyHigh (spokeDeficit)
open Erdos151.Order67.TwelveHighUpper (eightTenHighs)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

/-- Zero total outsider excess forces every low outsider to have at most two
bare contacts into a maximum independent thirteen-set. -/
theorem P_seven_low_outsider_contacts_le_two_of_zero_excess
    (hE : outsiderExcess G I = 0) {x : Fin 67}
    (hx : x ∈ (univ \ I) \ H) : bareContacts G I x ≤ 2 := by
  classical
  have hxOut : x ∈ univ \ I := (mem_sdiff.mp hx).1
  have hterm : bareContacts G I x - 2 ≤ outsiderExcess G I := by
    unfold outsiderExcess
    exact Finset.single_le_sum (s := univ \ I)
      (f := fun y => bareContacts G I y - 2) (fun y hy => Nat.zero_le _) hxOut
  omega

/-- The same pointwise bound follows from zero omitted-low excess alone. -/
theorem P_seven_low_outsider_contacts_le_two_of_omitted_low_excess_zero
    (hEL : (∑ y ∈ (univ \ I) \ H, (bareContacts G I y - 2)) = 0)
    {x : Fin 67} (hx : x ∈ (univ \ I) \ H) : bareContacts G I x ≤ 2 := by
  classical
  have hterm : bareContacts G I x - 2 ≤
      (∑ y ∈ (univ \ I) \ H, (bareContacts G I y - 2)) := by
    apply Finset.single_le_sum (s := (univ \ I) \ H)
      (f := fun y => bareContacts G I y - 2) (fun y hy => Nat.zero_le _)
    exact hx
  omega

/-- If all six selected highs are in `P`, then the omitted-low excess vanishes.
The high rows contribute exactly `60`; the seven selected lows have degree at
most `35`, and the global order-67 budget is `95`. -/
theorem P_seven_omitted_low_excess_zero_of_six_selected_P
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ v, v ∉ H → bareDegree G v ≤ 5)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hSix : (I ∩ H).card = 6)
    (hAllP : I ∩ H ⊆ eightTenHighs G H) :
    (∑ x ∈ (univ \ I) \ H, (bareContacts G I x - 2)) = 0 := by
  classical
  have hPsubH : eightTenHighs G H ⊆ H := fun v hv => (mem_filter.mp hv).1
  have hEachHigh : ∀ v ∈ I ∩ H, bareDegree G v = 10 := by
    intro v hv
    have hvP := hAllP hv
    exact (mem_filter.mp hvP).2.2
  have hHighSum : (∑ v ∈ I ∩ H, bareDegree G v) = 60 := by
    rw [sum_congr rfl hEachHigh, sum_const, smul_eq_mul, hSix]
  have hLowCard : (I \ H).card = 7 := by
    have h := card_sdiff_add_card_inter I H
    rw [hI13, hSix] at h
    omega
  have hLowSum : (∑ v ∈ I \ H, bareDegree G v) ≤ 35 := by
    have hEach : ∀ v ∈ I \ H, bareDegree G v ≤ 5 :=
      fun v hv => hLow v (mem_sdiff.mp hv).2
    have h := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hLowCard] at h
    exact h
  have hParts : (∑ y ∈ I, bareDegree G y) =
      (∑ y ∈ I ∩ H, bareDegree G y) + ∑ y ∈ I \ H, bareDegree G y := by
    have hd : Disjoint (I ∩ H) (I \ H) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      exact (mem_sdiff.mp hy).2 (mem_inter.mp hx).2
    have hu : (I ∩ H) ∪ (I \ H) = I := by
      ext x
      simp only [mem_union, mem_inter, mem_sdiff]
      tauto
    conv_lhs => rw [← hu]
    exact sum_union hd
  have hB : (∑ y ∈ I, bareDegree G y) ≤ 95 := by
    rw [hParts, hHighSum]
    omega
  have hE := outsiderExcess_eq_zero_of_B_le hNo14 hI hI13 hB
  have hLowExcessLe :
      (∑ x ∈ (univ \ I) \ H, (bareContacts G I x - 2)) ≤ outsiderExcess G I := by
    unfold outsiderExcess
    exact sum_le_sum_of_subset_of_nonneg
      (s := (univ \ I) \ H) (t := univ \ I) (f := fun x => bareContacts G I x - 2)
      (by intro x hx; exact (mem_sdiff.mp hx).1) (by intro x hx _; exact Nat.zero_le _)
  omega

/-- For the five-selected `T1 = (11,6)` profile, spoke deficit two and the
exclusive-capacity inequality leave no excess on omitted low vertices. -/
theorem P_seven_omitted_low_excess_zero_of_T1
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v, v ∉ H → bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hw6 : (I ∩ H).card = 6)
    {w : Fin 67} (hwW : w ∈ (I ∩ H) \ eightTenHighs G H)
    (hdec : I ∩ H = (I ∩ eightTenHighs G H) ∪ {w})
    (hT1 : IsT1High G H w) :
    (∑ x ∈ (univ \ I) \ H, (bareContacts G I x - 2)) = 0 := by
  classical
  let P := eightTenHighs G H
  have hwNotP : w ∉ P := (mem_sdiff.mp hwW).2
  have hdisj : Disjoint (I ∩ P) {w} := by
    apply Finset.disjoint_left.mpr
    intro x hx hxw
    have hxP : x ∈ P := (mem_inter.mp hx).2
    have : x = w := mem_singleton.mp hxw
    subst x
    exact hwNotP hxP
  have hPdef : Finset.sum (I ∩ P) (fun v : Fin 67 => 8 - spokes G H v) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    have hp := (mem_filter.mp (mem_inter.mp hv).2).2.1
    omega
  have hDelta : spokeDeficit G H I = 2 := by
    unfold spokeDeficit
    rw [hdec, sum_union hdisj, sum_singleton, hPdef]
    obtain ⟨_, hc⟩ := hT1
    omega
  have hcap := P_seven_exclusive_capacity (G := G) (H := H)
    hG hNo14 hH hLow hSpokes hAlpha hQ hI hI13 hw6
  rw [hDelta] at hcap
  have hEL : (∑ x ∈ (univ \ I) \ H, (bareContacts G I x - 2)) ≤ 0 := by
    have hnonneg : 0 ≤ ((exclusiveLowSet G H P) ∩ I).card := Nat.zero_le _
    omega
  omega

/-- Uniform step 2 of the seven-P argument: every low outsider has at most two
bare contacts into any maximum thirteen-set. The hypotheses include the
exclusive-low floor from step 1; the five-P branch splits by the profile of its
unique selected high outside `P`. -/
theorem P_seven_step_two_low_outsider_contacts_le_two
    (hG : G.CliqueFree 4)
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v, v ∉ H → bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hQ : sevenElevenHighs G H = ∅)
    (hp7 : (eightTenHighs G H).card = 7)
    (hF : 38 ≤ (exclusiveLowSet G H (eightTenHighs G H)).card)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    {x : Fin 67} (hx : x ∈ (univ \ I) \ H) :
    bareContacts G I x ≤ 2 := by
  classical
  have hWidth := P_seven_width_six (G := G) (H := H)
    hG hNo14 hH hLow hSpokes hAlpha hF hI hI13
  have hiGe := P_seven_selected_ge_five (G := G) (H := H)
    hG hNo14 hH hLow hSpokes hAlpha hQ hp7 hF hI hI13
  have hiLe : (I ∩ eightTenHighs G H).card ≤ 6 := by
    have hsub : I ∩ eightTenHighs G H ⊆ I ∩ H := by
      intro y hy
      exact mem_inter.mpr ⟨(mem_inter.mp hy).1,
        (mem_filter.mp (mem_inter.mp hy).2).1⟩
    exact (card_le_card hsub).trans_eq hWidth
  by_cases hiSix : (I ∩ eightTenHighs G H).card = 6
  · have hAllP : I ∩ H ⊆ eightTenHighs G H := by
      intro y hy
      have hsub : I ∩ eightTenHighs G H ⊆ I ∩ H := by
        intro z hz
        exact mem_inter.mpr ⟨(mem_inter.mp hz).1,
          (mem_filter.mp (mem_inter.mp hz).2).1⟩
      have hEq : I ∩ eightTenHighs G H = I ∩ H := by
        exact Finset.eq_of_subset_of_card_le hsub (by rw [hiSix, hWidth])
      have hyP : y ∈ I ∩ eightTenHighs G H := by rw [hEq]; exact hy
      exact (mem_inter.mp hyP).2
    have hEL := P_seven_omitted_low_excess_zero_of_six_selected_P
      (G := G) (H := H) hNo14 hLow hI hI13 hWidth hAllP
    exact P_seven_low_outsider_contacts_le_two_of_omitted_low_excess_zero
      (G := G) (H := H) hEL hx
  · have hiFive : (I ∩ eightTenHighs G H).card = 5 := by omega
    obtain ⟨w, hwW, hdec, hprofile⟩ := P_seven_i_five_profile
      (G := G) (H := H) hG hNo14 hH hLow hSpokes hAlpha hQ hI hI13
      hiFive hWidth
    rcases hprofile with hR | hT0 | hT1
    · obtain ⟨hb, _hc⟩ := hR
      have hE := P_seven_i_five_excess_zero_of_bare_ten
        (G := G) (H := H) hNo14 hLow hI hI13 hiFive hWidth hwW hdec hb
      exact P_seven_low_outsider_contacts_le_two_of_zero_excess
        (G := G) (H := H) hE hx
    · obtain ⟨hb, _hc⟩ := hT0
      have hE := P_seven_i_five_excess_zero_of_bare_ten
        (G := G) (H := H) hNo14 hLow hI hI13 hiFive hWidth hwW hdec hb
      exact P_seven_low_outsider_contacts_le_two_of_zero_excess
        (G := G) (H := H) hE hx
    · have hEL := P_seven_omitted_low_excess_zero_of_T1
        (G := G) (H := H) hG hNo14 hH hLow hSpokes hAlpha hQ
        hI hI13 hWidth hwW hdec hT1
      exact P_seven_low_outsider_contacts_le_two_of_omitted_low_excess_zero
        (G := G) (H := H) hEL hx

#print axioms P_seven_low_outsider_contacts_le_two_of_zero_excess
#print axioms P_seven_low_outsider_contacts_le_two_of_omitted_low_excess_zero
#print axioms P_seven_omitted_low_excess_zero_of_six_selected_P
#print axioms P_seven_omitted_low_excess_zero_of_T1
#print axioms P_seven_step_two_low_outsider_contacts_le_two

end Erdos151.Order67.ThirteenHighThirteen
