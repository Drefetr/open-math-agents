import Order67NineHighCutModel
import Order67TriangleFreeAtlasEightBase
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Nat.Bitwise

/-! Computable packed supports for the nine-high projection. -/
namespace Erdos151.Order67

open Finset SimpleGraph

abbrev NineHighMask := Fin 512

theorem nine_high_mask_inter (m n : Nat) :
    atlasMaskOfNat 9 (m &&& n) = atlasMaskOfNat 9 m ∩ atlasMaskOfNat 9 n := by
  ext x
  simp [atlasMaskOfNat, Bool.and_eq_true]

private def nineHighPopcount3 (m : Nat) : Nat :=
  (#[0, 1, 1, 2, 1, 2, 2, 3] : Array Nat)[m % 8]?.getD 0

private def nineHighPopcountPacked (m : Nat) : Nat :=
  nineHighPopcount3 m + nineHighPopcount3 (m / 8) + nineHighPopcount3 (m / 64)

/-- The number of present vertices among the nine low bits. -/
def nineHighPopcount (m : Nat) : Nat :=
  nineHighPopcountPacked (m % 512)

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem nineHighPopcountBlock0 :
    ∀ j : Fin 64, nineHighPopcountPacked (0 + j.val) = (atlasMaskOfNat 9 (0 + j.val)).card := by
  decide +kernel

private theorem nineHighPopcountBlock1 :
    ∀ j : Fin 64, nineHighPopcountPacked (64 + j.val) = (atlasMaskOfNat 9 (64 + j.val)).card := by
  decide +kernel

private theorem nineHighPopcountBlock2 :
    ∀ j : Fin 64, nineHighPopcountPacked (128 + j.val) = (atlasMaskOfNat 9 (128 + j.val)).card := by
  decide +kernel

private theorem nineHighPopcountBlock3 :
    ∀ j : Fin 64, nineHighPopcountPacked (192 + j.val) = (atlasMaskOfNat 9 (192 + j.val)).card := by
  decide +kernel

private theorem nineHighPopcountBlock4 :
    ∀ j : Fin 64, nineHighPopcountPacked (256 + j.val) = (atlasMaskOfNat 9 (256 + j.val)).card := by
  decide +kernel

private theorem nineHighPopcountBlock5 :
    ∀ j : Fin 64, nineHighPopcountPacked (320 + j.val) = (atlasMaskOfNat 9 (320 + j.val)).card := by
  decide +kernel

private theorem nineHighPopcountBlock6 :
    ∀ j : Fin 64, nineHighPopcountPacked (384 + j.val) = (atlasMaskOfNat 9 (384 + j.val)).card := by
  decide +kernel

private theorem nineHighPopcountBlock7 :
    ∀ j : Fin 64, nineHighPopcountPacked (448 + j.val) = (atlasMaskOfNat 9 (448 + j.val)).card := by
  decide +kernel

private theorem nine_high_popcount_of_block {base m : Nat}
    (h : ∀ j : Fin 64, nineHighPopcountPacked (base + j.val) = (atlasMaskOfNat 9 (base + j.val)).card)
    (hLo : base ≤ m) (hHi : m < base + 64) :
    nineHighPopcountPacked m = (atlasMaskOfNat 9 m).card := by
  have hCheck := h ⟨m - base, by omega⟩
  change nineHighPopcountPacked (base + (m - base)) = (atlasMaskOfNat 9 (base + (m - base))).card at hCheck
  simpa [Nat.add_sub_of_le hLo] using hCheck

private theorem nine_high_popcount_small (m : Nat) (hm : m < 512) :
    nineHighPopcountPacked m = (atlasMaskOfNat 9 m).card := by
  by_cases h0 : m < 64
  · exact nine_high_popcount_of_block nineHighPopcountBlock0 (by omega) (by omega)
  by_cases h1 : m < 128
  · exact nine_high_popcount_of_block nineHighPopcountBlock1 (by omega) (by omega)
  by_cases h2 : m < 192
  · exact nine_high_popcount_of_block nineHighPopcountBlock2 (by omega) (by omega)
  by_cases h3 : m < 256
  · exact nine_high_popcount_of_block nineHighPopcountBlock3 (by omega) (by omega)
  by_cases h4 : m < 320
  · exact nine_high_popcount_of_block nineHighPopcountBlock4 (by omega) (by omega)
  by_cases h5 : m < 384
  · exact nine_high_popcount_of_block nineHighPopcountBlock5 (by omega) (by omega)
  by_cases h6 : m < 448
  · exact nine_high_popcount_of_block nineHighPopcountBlock6 (by omega) (by omega)
  exact nine_high_popcount_of_block nineHighPopcountBlock7 (by omega) (by omega)

theorem nine_high_popcount_card (m : Nat) :
    nineHighPopcount m = (atlasMaskOfNat 9 m).card := by
  unfold nineHighPopcount
  rw [nine_high_popcount_small (m % 512) (Nat.mod_lt _ (by decide))]
  apply congrArg Finset.card
  change atlasMaskOfNat 9 (m % 2 ^ 9) = atlasMaskOfNat 9 m
  ext v
  simp only [atlasMaskOfNat, mem_filter, mem_univ, true_and]
  rw [Nat.testBit_mod_two_pow]
  simp [v.isLt]

theorem nine_high_popcount_zero_iff (m : Nat) :
    nineHighPopcount m = 0 ↔ m % 512 = 0 := by
  rw [nine_high_popcount_card, card_eq_zero]
  constructor
  · intro hEmpty
    apply Nat.eq_of_testBit_eq
    intro i
    change (m % 2 ^ 9).testBit i = (0 : Nat).testBit i
    rw [Nat.testBit_mod_two_pow]
    by_cases hi : i < 9
    · have hBit : m.testBit i = false := by
        cases hb : m.testBit i
        · rfl
        · have hm : (⟨i, hi⟩ : Fin 9) ∈ atlasMaskOfNat 9 m := by simp [atlasMaskOfNat, hb]
          rw [hEmpty] at hm
          exact (notMem_empty _ hm).elim
      simp [hi, hBit]
    · simp [hi]
  · intro hm
    ext v
    have h := congrArg (fun z : Nat => z.testBit v.val) hm
    change (m % 2 ^ 9).testBit v.val = (0 : Nat).testBit v.val at h
    rw [Nat.testBit_mod_two_pow] at h
    have hBit : m.testBit v.val = false := by simpa [v.isLt] using h
    simp [atlasMaskOfNat, hBit]

def nineHighPackedRow (rows : Array Nat) (v : Fin 9) : Nat :=
  rows[v.val]?.getD 0

/-- Validate the packed row bits against the atlas adjacency relation. -/
def nineHighPackedRowsCheck (rows : Array Nat) : Bool :=
  (List.finRange 9).all fun u => (List.finRange 9).all fun v =>
    decide ((atlasGraphOfRows (n := 9) rows).Adj u v ↔
      (nineHighPackedRow rows u).testBit v.val = true)

theorem nine_high_packed_rows_sound {rows : Array Nat} (h : nineHighPackedRowsCheck rows = true) :
    ∀ u v, (atlasGraphOfRows (n := 9) rows).Adj u v ↔
      (nineHighPackedRow rows u).testBit v.val = true := by
  intro u v
  have hu := List.all_eq_true.mp h u (List.mem_finRange u)
  exact of_decide_eq_true (List.all_eq_true.mp hu v (List.mem_finRange v))

theorem nine_high_packed_neighbor_set {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true) (u : Fin 9) :
    atlasMaskOfNat 9 (row u) = B.neighborFinset u := by
  ext v
  simpa [atlasMaskOfNat] using (hAdj u v).symm

theorem nine_high_packed_degree {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true) (u : Fin 9) :
    nineHighPopcount (row u) = B.degree u := by
  rw [nine_high_popcount_card, nine_high_packed_neighbor_set hAdj, B.card_neighborFinset_eq_degree]

theorem nine_high_packed_contacts {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true)
    (u : Fin 9) (m : Nat) :
    nineHighPopcount (row u &&& m) = ((atlasMaskOfNat 9 m).filter (B.Adj u)).card := by
  rw [nine_high_popcount_card, nine_high_mask_inter, nine_high_packed_neighbor_set hAdj]
  apply congrArg Finset.card
  ext v
  simp [and_comm]

def nineHighPackedEffective (row : Fin 9 → Nat) (c : Fin 9 → Nat) (m : Nat) : Nat :=
  5 * (9 - nineHighPopcount m) +
    ∑ v : Fin 9, if m.testBit v.val = true then c v else min 2 (nineHighPopcount (row v &&& m))

theorem nine_high_packed_effective {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true)
    (c : Fin 9 → Nat) (m : Nat) :
    nineHighPackedEffective row c m = nineHighProjectedEffectiveCap B c (atlasMaskOfNat 9 m) := by
  have hOutside : (univ.filter fun v : Fin 9 => ¬ m.testBit v.val = true) =
      univ \ atlasMaskOfNat 9 m := by
    ext v
    simp [atlasMaskOfNat]
  have hSum : (∑ v ∈ univ \ atlasMaskOfNat 9 m, min 2 (nineHighPopcount (row v &&& m))) =
      ∑ v ∈ univ \ atlasMaskOfNat 9 m, min 2 ((atlasMaskOfNat 9 m).filter (B.Adj v)).card :=
    sum_congr rfl (fun v _ => congrArg (min 2) (nine_high_packed_contacts hAdj v m))
  rw [nineHighPackedEffective, nineHighProjectedEffectiveCap, nine_high_popcount_card m,
    sum_ite, hOutside, hSum, add_assoc]
  simp only [atlasMaskOfNat]

def NineHighPackedRetention (row : Fin 9 → Nat) (c : Fin 9 → Nat) (u : Fin 9) (m : Nat) : Prop :=
  let j := nineHighPopcount m
  let d := nineHighPopcount (row u)
  let e := nineHighPopcount (row u &&& m)
  let q := 5 - e
  d - e ≤ 2 ∧ j - e ≤ 4 ∧ q ≤ c u ∧ q ≤ 9 - j ∧
  52 + (e + q - 2) ≤
    5 * (9 - j) + (∑ x ∈ atlasMaskOfNat 9 m, (c x + nineHighPopcount (row x))) ∧
  52 + q + min 2 e ≤ nineHighPackedEffective row c m + 2

instance (row : Fin 9 → Nat) (c : Fin 9 → Nat) (u : Fin 9) (m : Nat) :
    Decidable (NineHighPackedRetention row c u m) := by
  unfold NineHighPackedRetention
  infer_instance

theorem nine_high_packed_retention_iff {B : SimpleGraph (Fin 9)} [DecidableRel B.Adj]
    {row : Fin 9 → Nat} (hAdj : ∀ u v, B.Adj u v ↔ (row u).testBit v.val = true)
    (c : Fin 9 → Nat) (u : Fin 9) (m : Nat) :
    NineHighPackedRetention row c u m ↔ NineHighProjectedRetention B c u (atlasMaskOfNat 9 m) := by
  simp only [NineHighPackedRetention, NineHighProjectedRetention, nine_high_packed_degree hAdj,
    nine_high_packed_contacts hAdj, nine_high_popcount_card, nine_high_packed_effective hAdj]

end Erdos151.Order67
