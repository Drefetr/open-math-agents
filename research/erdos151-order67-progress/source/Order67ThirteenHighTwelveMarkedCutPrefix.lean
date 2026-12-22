import Order67ThirteenHighTwelvePositiveMaximumCut
import Order67ThirteenHighTwelveCutRowWords
import Mathlib.Order.Interval.Finset.Fin

/-! Sorted incidence places the three actual isolated marks in the first three selected positions. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open RankTenJoint (selectedLabels)
open scoped Classical

theorem sorted_zero_positions {w : Nat} {m : Fin w → Nat} (hm : Monotone m)
    (j : Fin w) : m j = 0 ↔ j.val < (univ.filter (fun z => m z = 0)).card := by
  let Z := univ.filter (fun z => m z = 0)
  constructor
  · intro hj
    have hSub : Iic j ⊆ Z := fun v hv => mem_filter.mpr ⟨mem_univ _,by
      have hh := hm (mem_Iic.mp hv)
      omega⟩
    have h := card_le_card hSub
    rw [Fin.card_Iic] at h
    exact h
  · intro hj
    by_contra hNon
    have hSub : Z ⊆ Iio j := by
      intro v hv
      apply mem_Iio.mpr
      by_contra! hle
      have h := hm hle
      have hv0 := (mem_filter.mp hv).2
      omega
    have h := card_le_card hSub
    rw [Fin.card_Iio] at h
    exact (Nat.not_lt_of_ge h) hj

theorem three_marks_sorted_cut_word {r w : Nat} (hw : r+w=13) (hR : r ≤ 7)
    {e : Fin 13 ↪ Fin 67} {H M : Finset (Fin 67)} {m : Fin w → Nat} {u : Fin r}
    (hSub : M ⊆ H) (hc : M.card = 3) (hm : Monotone m) (hb : ∀ j, m j < 2^r)
    (hImg : univ.map e = H) (hOut : ∀ i, e (cutIndex hw (.inl i)) ∉ M)
    (hIn : ∀ j, ((m j).testBit u = true ↔ e (insideLabel hw j) ∉ M) ∧
      (e (insideLabel hw j) ∈ M → ∀ i : Fin r, (m j).testBit i = false)) :
    (∀ j, m j = 0 ↔ j.val < 3) ∧ 7 <<< r = setWord (selectedLabels e M) := by
  let g : Fin w ↪ Fin 67 := ⟨fun j => e (insideLabel hw j),fun _ _ hh =>
    Sum.inr.inj ((cutIndex hw).injective (e.injective hh))⟩
  have hZero (j : Fin w) : m j = 0 ↔ g j ∈ M := by
    constructor
    · intro hz
      by_contra hn
      have hh := (hIn j).1.mpr hn
      simp [hz] at hh
    · intro hz
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases hi : i < r
      · simpa using (hIn j).2 hz ⟨i,hi⟩
      · have hPow := (hb j).trans_le (Nat.pow_le_pow_right (by decide) (by omega : r ≤ i))
        simp [Nat.testBit_lt_two_pow hPow]
  let Z := univ.filter (fun j => m j = 0)
  have hMap : Z.map g = M := by
    ext v
    constructor
    · intro hh
      obtain ⟨j,hj,rfl⟩ := mem_map.mp hh
      exact (hZero j).mp (mem_filter.mp hj).2
    · intro hh
      have hv := hSub hh
      rw [← hImg] at hv
      obtain ⟨a,_,rfl⟩ := mem_map.mp hv
      obtain ⟨a,rfl⟩ := (cutIndex hw).surjective a
      cases a with
      | inl i => exact (hOut i hh).elim
      | inr j => exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hZero j).mpr hh⟩,rfl⟩
  have hZ : Z.card = 3 := by rw [← hc,← hMap,card_map]
  have hPrefix (j : Fin w) : m j = 0 ↔ j.val < 3 := by
    simpa only [← hZ] using sorted_zero_positions hm j
  refine ⟨hPrefix,?_⟩
  apply Nat.eq_of_testBit_eq
  intro n
  have h7 (a : Nat) : (7 : Nat).testBit a = decide (a < 3) :=
    Nat.testBit_two_pow_sub_one 3 a
  rw [Nat.testBit_shiftLeft,h7]
  by_cases hn : n < 13
  · let i : Fin 13 := ⟨n,hn⟩
    change (decide (i.val ≥ r) && decide (i.val-r < 3)) = (setWord (selectedLabels e M)).testBit i.val
    apply Bool.eq_iff_iff.mpr
    rw [setWord_test]
    obtain ⟨a,ha⟩ := (cutIndex hw).surjective i
    rw [← ha]
    cases a with
    | inl j =>
      have hj : (cutIndex hw (.inl j)).val = j.val := rfl
      simp [hj,show ¬ j.val ≥ r by omega,selectedLabels,hOut j]
    | inr j =>
      have hj : (cutIndex hw (.inr j)).val = r+j.val := rfl
      have hmj : e (cutIndex hw (.inr j)) ∈ M ↔ j.val < 3 := (hZero j).symm.trans (hPrefix j)
      simp [hj,selectedLabels,hmj]
  · have hBound := encodeRow_lt (fun k : Fin 13 => decide (k ∈ selectedLabels e M))
    have hLt : setWord (selectedLabels e M) < 2^n :=
      hBound.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 13 ≤ n))
    simp [Nat.testBit_lt_two_pow hLt,show ¬ n-r < 3 by omega]

#print axioms sorted_zero_positions
#print axioms three_marks_sorted_cut_word
end Erdos151.Order67.RankTwelveSupport
