import Order67ThirteenHighThirteenPEightSix

/-!
# The total-excess identity

For an independent thirteen-set `I`, the degree sum `B`, the number `a` of
outsiders with exactly one contact, and the total excess `E` satisfy

  `B + a = 2 * 54 + E`.

Since `a <= 13`, this gives `E + 95 <= B`.  Hence `B <= 95` forces `E = 0`, and
`B <= 96` forces `E <= 1`.
-/

set_option linter.unnecessarySeqFocus false

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}

private theorem bare_symm_excess {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨v, hvy, hvx⟩ => h.2 ⟨v, hvx, hvy⟩⟩

open Classical in
/-- The degree sum plus the one-contact count balances twice the outsider number
against the total excess. -/
theorem sum_contacts_add_ones
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    (∑ x ∈ univ \ I, bareContacts G I x) +
        ((univ \ I).filter (fun x => bareContacts G I x = 1)).card =
      2 * (univ \ I).card + outsiderExcess G I := by
  classical
  have hpos : ∀ x ∈ univ \ I, 1 ≤ bareContacts G I x := by
    intro x hx
    obtain ⟨y, hyI, hyB⟩ := bare_contact_of_independent_thirteen hNo14 hI hI13
      (mem_sdiff.mp hx).2
    exact card_pos.mpr ⟨y, mem_filter.mpr ⟨hyI, bare_symm_excess hyB⟩⟩
  have hpoint : ∀ x ∈ univ \ I,
      bareContacts G I x + (if bareContacts G I x = 1 then 1 else 0) =
        2 + (bareContacts G I x - 2) := by
    intro x hx
    have hp := hpos x hx
    by_cases h : bareContacts G I x = 1 <;> simp [h] <;> omega
  have h := Finset.sum_congr rfl hpoint
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at h
  rw [show (∑ x ∈ univ \ I, (if bareContacts G I x = 1 then 1 else 0)) =
      ((univ \ I).filter (fun x => bareContacts G I x = 1)).card from by
    rw [sum_boole]
    simp] at h
  have hE : (∑ x ∈ univ \ I, (bareContacts G I x - 2)) = outsiderExcess G I := rfl
  rw [hE] at h
  rw [Nat.mul_comm] at h
  exact h

open Classical in
/-- `E + 95 <= B` for every independent thirteen-set. -/
theorem outsiderExcess_add_95_le
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13) :
    outsiderExcess G I + 95 ≤ ∑ y ∈ I, bareDegree G y := by
  classical
  have hsum := sum_bareDegree_eq_sum_contacts (G := G) (I := I) hI
  have hident := sum_contacts_add_ones (G := G) (I := I) hNo14 hI hI13
  have ha : ((univ \ I).filter (fun x => bareContacts G I x = 1)).card ≤ 13 :=
    thirteen_thirteen_one_contact_card_le hNo14 hI hI13
  have hcard : (univ \ I).card = 54 := by
    rw [card_sdiff_of_subset (subset_univ I), card_univ, Fintype.card_fin, hI13]
  rw [hcard] at hident
  rw [← hsum] at hident
  omega

open Classical in
/-- With degree sum at most `95` the total excess vanishes. -/
theorem outsiderExcess_eq_zero_of_B_le
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hB : (∑ y ∈ I, bareDegree G y) ≤ 95) :
    outsiderExcess G I = 0 := by
  have h := outsiderExcess_add_95_le hNo14 hI hI13
  omega

open Classical in
/-- With degree sum at most `96` the total excess is at most one. -/
theorem outsiderExcess_le_one_of_B_le
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hB : (∑ y ∈ I, bareDegree G y) ≤ 96) :
    outsiderExcess G I ≤ 1 := by
  have h := outsiderExcess_add_95_le hNo14 hI hI13
  omega

#print axioms sum_contacts_add_ones
#print axioms outsiderExcess_add_95_le
#print axioms outsiderExcess_eq_zero_of_B_le
#print axioms outsiderExcess_le_one_of_B_le

open Classical in
/-- A maximum set with six highs has high bare-degree sum at least `60`. -/
theorem high_sum_ge_sixty
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hI : G.IsIndepSet I) (hI13 : I.card = 13)
    (hw : (I ∩ H).card = 6) :
    60 ≤ ∑ v ∈ I ∩ H, bareDegree G v := by
  classical
  have hB := thirteen_thirteen_bare_sum_ge hG hNo14 hI hI13
  have hsplit := Finset.sum_sdiff (f := fun v => bareDegree G v)
    (show I ∩ H ⊆ I from inter_subset_left)
  have hLI : (I \ H).card = 7 := by
    have := card_sdiff_add_card_inter I H
    omega
  have hlow : (∑ v ∈ I \ H, bareDegree G v) ≤ 35 := by
    have hEach : ∀ v ∈ I \ H, bareDegree G v ≤ 5 := fun v hv => hLow v (mem_sdiff.mp hv).2
    have hsum := sum_le_sum hEach
    rw [sum_const, smul_eq_mul, hLI] at hsum
    exact hsum
  have hdiff : I \ (I ∩ H) = I \ H := by
    ext x
    simp only [mem_sdiff, mem_inter]
    tauto
  rw [hdiff] at hsplit
  omega

#print axioms high_sum_ge_sixty

end Erdos151.Order67.ThirteenHighThirteen
