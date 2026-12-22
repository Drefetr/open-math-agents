import Order67ThirteenHighTwelveNoEightEightAStarProbes
import Order67ThirteenHighTwelveRegularFourMarkLowSides
import Order67ThirteenHighTwelveRegularExclusiveRows
import Order67ThirteenHighTwelveRegularHubZeroLows

/-! The eight-A star cannot accommodate all regular-high low incidences. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open TwelveHighUpper (exclusiveLows)
open RankTwelveCrossing
open ThirteenHighThirteen (bareContacts_union_disjoint)

open Classical in
theorem rank_twelve_no_eight_all_nine_eight_a_one_five_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hwH : w ∈ H) (hw5 : spokes G H w = 5)
    (hA8 : (H.filter (fun v => spokes G H v = 7)).card = 8)
    (hM4 : (H.filter (fun v => spokes G H v = 6)).card = 4)
    (hD : H \ H.filter (fun v => spokes G H v = 7) = H.filter (fun v => spokes G H v = 6) ∪ {w}) : False := by
  let P := H.erase w
  let M := H.filter (fun v => spokes G H v = 6)
  let A := H.filter (fun v => spokes G H v = 7)
  let Q := oneLowerAProbe G H P
  let L := lows H
  change A.card = 8 at hA8
  change M.card = 4 at hM4
  change H \ A = M ∪ {w} at hD
  obtain ⟨hW, hReg, hOmitHub⟩ := rank_twelve_no_eight_all_nine_eight_a_one_five_star ctx hH hAlpha hSp
    hB hwH hw5 hA8 hM4 hD
  change H.filter (Bare G w) = M at hW
  change ∀ v ∈ P, bareContacts G P v = 2 at hReg
  have hP12 : P.card = 12 := by simp [P, card_erase_of_mem hwH, hH]
  have hL54 : L.card = 54 := by simp [L, lows, card_sdiff_of_subset (subset_univ H), hH]
  have hMP : M ⊆ P := fun x hx =>
    let hx' := mem_filter.mp (hW.symm ▸ hx)
    mem_erase.mpr ⟨hx'.2.1.ne.symm, hx'.1⟩
  have hAP : A ⊆ P := by
    intro x hx
    obtain ⟨hxH, hx7⟩ := mem_filter.mp hx
    exact mem_erase.mpr ⟨fun h => by rw [h] at hx7; omega, hxH⟩
  have hAM : Disjoint A M := disjoint_left.mpr fun v ha hm => by
    have ha7 := (mem_filter.mp ha).2
    have hm6 := (mem_filter.mp hm).2
    omega
  have hPPart : A ∪ M = P := by
    apply subset_antisymm (union_subset hAP hMP)
    intro x hx
    obtain ⟨hxw, hxH⟩ := mem_erase.mp hx
    by_cases hxA : x ∈ A
    · exact mem_union_left _ hxA
    · have := hD ▸ (mem_sdiff.mpr ⟨hxH, hxA⟩ : x ∈ H \ A)
      exact mem_union_right _ ((mem_union.mp this).resolve_right fun h => hxw (mem_singleton.mp h))
  have hMInd (x : Fin 67) (hx : x ∈ M) (y : Fin 67) (hy : y ∈ M) : ¬ Bare G x y :=
    fun h => h.2 ⟨w, (mem_filter.mp (hW.symm ▸ hx)).2.1, (mem_filter.mp (hW.symm ▸ hy)).2.1⟩
  have hReal (a : Fin 67) (ha : a ∈ A) : ∃ X ∈ Q, a ∉ X ∧
      ∃ R : Finset (Fin 67), R ⊆ L ∧ R ⊆ exclusiveLows G P a ∧ 5 ≤ R.card :=
    rank_twelve_eight_a_star_actual_probe ctx hH hAlpha hSp hB hwH (mem_filter.mp ha).1 (mem_filter.mp ha).2 hReg hOmitHub
  have hRows (a : Fin 67) (ha : a ∈ A) : ∃ R : Finset (Fin 67), R ⊆ L ∧ R ⊆ exclusiveLows G P a ∧ 5 ≤ R.card := by
    obtain ⟨_, _, _, h⟩ := hReal a ha
    exact h
  have hSub (S : Finset (Fin 67)) (hS : S ∈ Q) : S ⊆ P := hS.1
  have hI (S : Finset (Fin 67)) (hS : S ∈ Q) : G.IsIndepSet S := by
    obtain ⟨_, J, _, _, _, _, hJ, _, _, _, rfl, _, _⟩ := hS
    exact hJ.mono (coe_subset.mpr inter_subset_left)
  have hWidth (S : Finset (Fin 67)) (hS : S ∈ Q) : S.card = 6 := by
    obtain ⟨_, J, _, _, _, _, _, _, _, hWidth, rfl, _, _⟩ := hS
    exact hWidth
  have hCount (S : Finset (Fin 67)) (hS : S ∈ Q) : (S ∩ M).card ≤ 2 := by
    obtain ⟨_, J, a, haH, _, _, hJ, _, hJ11, _, rfl, hRet, _⟩ := hS
    have hD := rank_twelve_eleven_retaining_five_deficit_le_two ctx hH hAlpha hSp haH hJ hJ11 hRet
    let B := (J ∩ H) ∩ M
    have hOne (v : Fin 67) (hv : v ∈ B) : 7 - spokes G H v = 1 := by rw [(mem_filter.mp (mem_inter.mp hv).2).2]
    have hSum : (∑ v ∈ B, (7 - spokes G H v)) = B.card := by
      rw [show (∑ v ∈ B, (7 - spokes G H v)) = ∑ _v ∈ B, (1 : ℕ) from sum_congr rfl hOne, sum_const, smul_eq_mul, mul_one]
    have hUp := sum_le_sum_of_subset_of_nonneg (f := fun v => 7 - spokes G H v)
      (show B ⊆ J ∩ H from inter_subset_left) (fun _ _ _ => Nat.zero_le _)
    change (∑ v ∈ B, (7 - spokes G H v)) ≤ _ at hUp
    change B.card ≤ 2
    omega
  have hOmit (a : Fin 67) (ha : a ∈ P \ M) : ∃ S ∈ Q, a ∉ S := by
    have ha' : a ∈ A ∪ M := hPPart.symm ▸ (mem_sdiff.mp ha).1
    obtain ⟨S, hS, haS, _⟩ := hReal a ((mem_union.mp ha').resolve_right (mem_sdiff.mp ha).2)
    exact ⟨S, hS, haS⟩
  have hSome : Q.Nonempty := by
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < A.card from by omega)
    obtain ⟨S, hS, _, _⟩ := hReal a ha
    exact ⟨S, hS⟩
  have hB' : ∀ v ∈ H, bareDegree G v ≤ 9 := fun v hv => (hB v hv).le
  have hContact (S : Finset (Fin 67)) (hS : S ∈ Q) := rank_twelve_pure_probe_low_contact_cap ctx hH hAlpha hB' hS
  obtain ⟨Z, hZ, hZ5, hZero⟩ := rank_twelve_regular_hub_five_zero_lows ctx hH hAlpha hSp hB' hwH
    (by omega) hReg
  let E := L.filter (fun l => bareContacts G P l = 1)
  obtain ⟨EA, hEA, hEA40, _⟩ := exclusive_low_rows_incidence hAP hRows
  have hE40 := hEA40.trans (card_le_card hEA)
  change 5 * A.card ≤ E.card at hE40
  have hSpA (B : Finset (Fin 67)) (hBA : B ⊆ A) : (∑ v ∈ B, spokes G H v) = 7 * B.card := by
    rw [show (∑ v ∈ B, spokes G H v) = ∑ _v ∈ B, (7 : ℕ) from sum_congr rfl (fun v hv => (mem_filter.mp (hBA hv)).2),
      sum_const, smul_eq_mul, Nat.mul_comm B.card 7]
  have hSpM : (∑ v ∈ M, spokes G H v) = 24 := by
    rw [show (∑ v ∈ M, spokes G H v) = ∑ _v ∈ M, (6 : ℕ) from sum_congr rfl (fun v hv => (mem_filter.mp hv).2),
      sum_const, smul_eq_mul, hM4]
  have hP80 : (∑ v ∈ P, spokes G H v) = 80 := by
    rw [← hPPart, sum_union hAM, hSpA A Subset.rfl, hA8, hSpM]
  have hNo (X : Finset (Fin 67)) (hX : X ∈ Q) (Y : Finset (Fin 67)) (hY : Y ∈ Q)
      (hd : Disjoint X Y) (he : X ∪ Y = P) : False := by
    have hCap := thirteen_high_relative_exclusive_incidence_of_contact_cap (G := G) (P := P) hH 4 hZ hZero
      (fun l hl => by
        have hxl := hContact X hX l (mem_sdiff.mp hl).1
        have hyl := hContact Y hY l (mem_sdiff.mp hl).1
        have hc := bareContacts_union_disjoint (G := G) hd l
        rw [he] at hc
        omega)
    change (∑ v ∈ P, spokes G H v) + 3 * E.card ≤ 4 * (54 - Z.card) at hCap
    omega
  obtain ⟨U, hUP, hU6, hMU, hLarge⟩ := regular_four_mark_low_sides hP12 hReg hMP hM4 hMInd
    hSome hSub hI hWidth hCount hOmit hNo hContact
  let B := U \ M
  have hB2 : B.card = 2 := by change (U \ M).card = 2; rw [card_sdiff_of_subset hMU, hU6, hM4]
  have hBA : B ⊆ A := by
    intro v hv
    obtain ⟨hvU, hvM⟩ := mem_sdiff.mp hv
    exact (mem_union.mp (hPPart.symm ▸ hUP hvU)).resolve_right hvM
  have hU38 : (∑ l ∈ L, bareContacts G U l) = 38 := by
    rw [sum_bareContacts_comm L U]
    change (∑ v ∈ U, spokes G H v) = 38
    have h := sum_sdiff (f := spokes G H) hMU
    change (∑ v ∈ B, spokes G H v) + _ = _ at h
    rw [hSpA B hBA, hB2, hSpM] at h
    omega
  obtain ⟨EU, hEU, hEU10, hEUP⟩ := exclusive_low_rows_incidence (hBA.trans hAP) (fun a ha => hRows a (hBA ha))
  have hUEx : 10 ≤ ∑ l ∈ E, bareContacts G U l := by
    have h := sum_le_sum_of_subset_of_nonneg (f := bareContacts G U) hEU (fun _ _ _ => Nat.zero_le _)
    change (∑ l ∈ EU, bareContacts G U l) ≤ ∑ l ∈ E, bareContacts G U l at h
    have hAt := sum_le_sum (s := EU) (f := fun _ => (1 : ℕ)) (g := bareContacts G U) (fun l hl => by
      have hLo := hEUP l hl
      have hUp : bareContacts G B l ≤ bareContacts G U l := card_le_card (filter_subset_filter _ sdiff_subset)
      omega)
    rw [sum_const, smul_eq_mul, mul_one] at hAt
    rw [hB2] at hEU10
    omega
  have hInc : (∑ l ∈ L, bareContacts G P l) = 80 := by
    rw [sum_bareContacts_comm L P]
    exact hP80
  have hLow (l : Fin 67) (hl : l ∈ L) : bareContacts G P l ≤ 5 :=
    (card_le_card (filter_subset_filter _ (subset_univ P))).trans (ctx.lowGrade l (mem_sdiff.mp hl).2)
  exact four_mark_low_pool_contradiction (E := E) hL54 (filter_subset _ _) hZ (by omega) hZ5
    (fun l hl => (mem_filter.mp hl).2) hZero hInc hU38 hUEx hLow hLarge

#print axioms rank_twelve_no_eight_all_nine_eight_a_one_five_impossible
end Erdos151.Order67
