import Order67ThirteenHighTwelveNoEightNoTenOneLowerMaximum

/-! At four marks the low incidence cap is exact, with eight five-contact lows. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_five_contact_lows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 7) (hB : ∀ x ∈ H, bareDegree G x ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8)
    (hOnly : ∀ x ∈ H, x ≠ u → bareDegree G x = 9) (hM : (H.filter (Bare G u)).card = 4) :
    ∃ R : Finset (Fin 67), R ⊆ lows H ∧ R.card = 8 ∧
      ∀ l ∈ R, bareContacts G (H.erase u) l = 5 := by
  let P := H.erase u
  let L := lows H
  let A := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 7)
  let E := L.filter (fun l => bareContacts G P l = 1)
  have hL : L.card = 54 := by simp [L, lows, card_sdiff_of_subset (subset_univ H), hH]
  obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
  let Z := I \ H
  have hI12 := hI.card_eq.trans hAlpha
  obtain ⟨_, hWidth, hZero, _⟩ := rank_twelve_no_eight_no_ten_one_lower_maximum ctx hH hAlpha hSp hB
    haH ha9 ha7 huH hu8 hOnly hI.isIndepSet hI12
  have hZ : Z ⊆ L := fun l hl => mem_sdiff.mpr ⟨mem_univ _, (mem_sdiff.mp hl).2⟩
  have hZ6 : Z.card = 6 := by
    have hc := (card_sdiff_add_card_inter I H).trans hI12
    change Z.card + (I ∩ H).card = 12 at hc
    omega
  have hEx := rank_twelve_no_eight_no_ten_one_lower_exclusive_count ctx hH hAlpha hSp hB huH hu8
  change 5 * A.card ≤ E.card at hEx
  obtain ⟨hAM, hSpokes, _⟩ := rank_twelve_no_eight_no_ten_one_lower_spoke_sets ctx hH hAlpha hSp hB
    haH ha9 ha7 huH hu8 hOnly
  change A.card + (H.filter (Bare G u)).card = 12 at hAM
  change (∑ v ∈ P, spokes G H v) + (H.filter (Bare G u)).card = 84 at hSpokes
  have hInc := thirteen_high_relative_exclusive_incidence_cap ctx hH (P := P) hZ hZero
  change (∑ v ∈ P, spokes G H v) + 4 * E.card ≤ 5 * (54 - Z.card) at hInc
  have hE40 : E.card = 40 := by omega
  have hEZ : Disjoint E Z := by
    apply Finset.disjoint_left.mpr
    intro l hlE hlZ
    have he := (mem_filter.mp hlE).2
    have hz := hZero l hlZ
    change bareContacts G P l = 0 at hz
    omega
  have hESub : E ⊆ L := filter_subset _ _
  let R := L \ (E ∪ Z)
  have hEZSub : E ∪ Z ⊆ L := union_subset hESub hZ
  have hR8 : R.card = 8 := by
    change (L \ (E ∪ Z)).card = 8
    rw [card_sdiff_of_subset hEZSub, card_union_of_disjoint hEZ, hL, hE40, hZ6]
  have hESum : (∑ l ∈ E, bareContacts G P l) = 40 := by
    rw [show (∑ l ∈ E, bareContacts G P l) = ∑ _l ∈ E, (1 : ℕ) from
      sum_congr rfl (fun l hl => (mem_filter.mp hl).2), sum_const, smul_eq_mul, hE40]
  have hZSum : (∑ l ∈ Z, bareContacts G P l) = 0 := sum_eq_zero hZero
  have hLSum : (∑ l ∈ L, bareContacts G P l) = 80 := by
    rw [sum_bareContacts_comm L P]
    change (∑ v ∈ P, spokes G H v) = 80
    omega
  have hSum := sum_sdiff (f := bareContacts G P) hEZSub
  rw [sum_union hEZ, hESum, hZSum, hLSum] at hSum
  change (∑ l ∈ R, bareContacts G P l) + (40 + 0) = 80 at hSum
  refine ⟨R, sdiff_subset, hR8, ?_⟩
  intro l hl
  have hCap (x : Fin 67) (hx : x ∈ R) : bareContacts G P x ≤ 5 :=
    (card_le_card (filter_subset_filter (Bare G x) (subset_univ P))).trans
      (ctx.lowGrade x (mem_sdiff.mp (mem_sdiff.mp hx).1).2)
  have hRem := sum_le_sum (s := R.erase l) (f := bareContacts G P) (g := fun _ => (5 : ℕ))
    (fun x hx => hCap x (mem_of_mem_erase hx))
  rw [sum_const, smul_eq_mul, card_erase_of_mem hl, hR8] at hRem
  have hSplit := sum_erase_add R (bareContacts G P) hl
  have hlCap := hCap l hl
  change bareContacts G P l = 5
  omega

#print axioms rank_twelve_no_eight_no_ten_one_lower_five_contact_lows
end Erdos151.Order67
