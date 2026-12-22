import Order67ThirteenHighTwelveNoEightNoTenOneLowerTerminalExclusive

/-! Disjoint retained low rows certify incidence lower bounds in selected portions of the high set. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open TwelveHighUpper (exclusiveLows)
open RankTwelveCrossing (flipBare)

open Classical in
theorem exclusive_low_rows_incidence
    {G : SimpleGraph (Fin 67)} {P B L : Finset (Fin 67)}
    (hBP : B ⊆ P) (hRows : ∀ b ∈ B, ∃ R : Finset (Fin 67), R ⊆ L ∧ R ⊆ exclusiveLows G P b ∧ 5 ≤ R.card) :
    ∃ E ⊆ L.filter (fun l => bareContacts G P l = 1), 5 * B.card ≤ E.card ∧
      ∀ l ∈ E, 0 < bareContacts G B l := by
  let R (b : Fin 67) : Finset (Fin 67) := if h : b ∈ B then Classical.choose (hRows b h) else ∅
  have hR (b : Fin 67) (hb : b ∈ B) : R b ⊆ L ∧ R b ⊆ exclusiveLows G P b ∧ 5 ≤ (R b).card := by
    simpa only [R, dif_pos hb] using Classical.choose_spec (hRows b hb)
  have hSep : (B : Set (Fin 67)).PairwiseDisjoint R := by
    intro x hx y hy hne
    apply Finset.disjoint_left.mpr
    intro l hlx hly
    have h1 := (mem_filter.mp ((hR x hx).2.1 hlx)).2
    have h2 := (mem_filter.mp ((hR y hy).2.1 hly)).2.1
    exact hne.symm (h1.2 y (hBP hy) h2)
  let E := B.biUnion R
  refine ⟨E, ?_, ?_, ?_⟩
  · intro l hl
    obtain ⟨b, hb, hlR⟩ := mem_biUnion.mp hl
    have he := (mem_filter.mp ((hR b hb).2.1 hlR)).2
    have hRow : P.filter (Bare G l) = {b} := by
      ext v
      simp only [mem_filter, mem_singleton]
      exact ⟨fun h => he.2 v h.1 (flipBare h.2), fun h => h.symm ▸ ⟨hBP hb, flipBare he.1⟩⟩
    refine mem_filter.mpr ⟨(hR b hb).1 hlR, ?_⟩
    change (P.filter (Bare G l)).card = 1
    rw [hRow, card_singleton]
  · change 5 * B.card ≤ (B.biUnion R).card
    rw [card_biUnion hSep]
    simpa [Nat.mul_comm] using sum_le_sum (s := B) (f := fun _ => (5 : ℕ)) (g := fun b => (R b).card)
      (fun b hb => (hR b hb).2.2)
  · intro l hl
    obtain ⟨b, hb, hlR⟩ := mem_biUnion.mp hl
    have h := (mem_filter.mp ((hR b hb).2.1 hlR)).2.1
    exact card_pos.mpr ⟨b, mem_filter.mpr ⟨hb, flipBare h⟩⟩

#print axioms exclusive_low_rows_incidence

open Classical in
theorem four_mark_low_pool_contradiction
    {G : SimpleGraph (Fin 67)} {P U L E Z : Finset (Fin 67)}
    (hL54 : L.card = 54) (hE : E ⊆ L) (hZ : Z ⊆ L) (hE40 : 40 ≤ E.card) (hZ5 : 5 ≤ Z.card)
    (hEin : ∀ l ∈ E, bareContacts G P l = 1) (hZero : ∀ l ∈ Z, bareContacts G P l = 0)
    (hP80 : (∑ l ∈ L, bareContacts G P l) = 80)
    (hU38 : (∑ l ∈ L, bareContacts G U l) = 38) (hEU : 10 ≤ ∑ l ∈ E, bareContacts G U l)
    (hCap : ∀ l ∈ L, bareContacts G P l ≤ 5)
    (hLarge : ∀ l ∈ L, 4 ≤ bareContacts G P l → bareContacts G P l = bareContacts G U l) : False := by
  let R := L \ (E ∪ Z)
  have hd : Disjoint E Z := disjoint_left.mpr fun l he hz => by
    have h1 := hEin l he
    have h0 := hZero l hz
    omega
  have hSub := union_subset hE hZ
  have hCard : R.card = 54 - (E.card + Z.card) := by
    change (L \ (E ∪ Z)).card = _
    rw [card_sdiff_of_subset hSub, hL54, card_union_of_disjoint hd]
  have hPool := card_le_card hSub
  rw [card_union_of_disjoint hd, hL54] at hPool
  have hEInc : (∑ l ∈ E, bareContacts G P l) = E.card := by
    rw [show (∑ l ∈ E, bareContacts G P l) = ∑ _l ∈ E, (1 : ℕ) from sum_congr rfl hEin,
      sum_const, smul_eq_mul, mul_one]
  have hRestP := sum_sdiff (f := bareContacts G P) hSub
  rw [sum_union hd, hEInc, sum_eq_zero hZero, hP80] at hRestP
  change (∑ l ∈ R, bareContacts G P l) + (E.card + 0) = 80 at hRestP
  have hRestU := sum_sdiff (f := bareContacts G U) hSub
  rw [sum_union hd, hU38] at hRestU
  change (∑ l ∈ R, bareContacts G U l) + _ = 38 at hRestU
  have hRow (l : Fin 67) (hl : l ∈ R) : 5 * bareContacts G P l ≤ 15 + 2 * bareContacts G U l := by
    have hlL := (mem_sdiff.mp hl).1
    have h5 := hCap l hlL
    by_cases h4 : 4 ≤ bareContacts G P l
    · have he := hLarge l hlL h4
      omega
    · omega
  have hSum := sum_le_sum hRow
  rw [← mul_sum, sum_add_distrib, sum_const, smul_eq_mul, ← mul_sum] at hSum
  omega

#print axioms four_mark_low_pool_contradiction
end Erdos151.Order67
