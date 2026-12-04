import Order67RootCoverageGroup106Packing
import Mathlib.Logic.Equiv.Fintype

/-! Relabel a global support to fixed old and outside prefixes. The old
rows are sorted within each of the selected and omitted blocks. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex liftVertex oldSelected outsideSelected
  B A regular B_card A_card regular_card disjoint_sides)

def oldPrefix (i : Nat) : Finset Old := univ.filter fun j => j.val < i

theorem oldPrefix_card {i : Nat} (hi : i ≤ 5) : (oldPrefix i).card = i := by
  have h : ∀ i : Fin 6, (oldPrefix i.val).card = i.val := by decide +kernel
  exact h ⟨i, by omega⟩

def regularPrefix (q : Nat) : Finset Outside := regular.filter fun j => j.val ≤ q

def outsidePrefix (q : Nat) (e : Bool) : Finset Outside :=
  if e then insert 0 (regularPrefix q) else regularPrefix q

theorem regularPrefix_card {q : Nat} (hq : q ≤ 4) : (regularPrefix q).card = q := by
  have h : ∀ q : Fin 5, (regularPrefix q.val).card = q.val := by decide +kernel
  exact h ⟨q, by omega⟩

private theorem outside_adj_of_sides (i j : Outside) : outside.Adj i j ↔
    (i ∈ regular ∧ j ∈ A) ∨ (j ∈ regular ∧ i ∈ A) := by
  have h : ∀ i j : Outside, outside.Adj i j ↔
      (i ∈ regular ∧ j ∈ A) ∨ (j ∈ regular ∧ i ∈ A) := by decide +kernel
  exact h i j

theorem outside_anchor {U : Finset Outside} (hU : U ⊆ B) :
    ∃ q : outside ≃g outside,
      U.map q.toEquiv.toEmbedding = outsidePrefix (U ∩ regular).card (decide ((0 : Outside) ∈ U)) := by
  let R := U.subtype (· ∈ regular)
  let k := (U ∩ regular).card
  let V := (regularPrefix k).subtype (· ∈ regular)
  have hK : k ≤ 4 := (card_le_card inter_subset_right).trans regular_card.le
  have hR : R.card = k := by
    rw [card_subtype]
    congr 1
  have hV : V.card = k := by
    have hSub : regularPrefix k ⊆ regular := filter_subset _ _
    rw [card_subtype, filter_eq_self.mpr (fun j hj => hSub hj), regularPrefix_card hK]
  obtain ⟨p, hp⟩ := Equiv.Perm.exists_map_finset_eq R V (hR.trans hV.symm)
  let perm := p.ofSubtype
  have hReg (j : Outside) : perm j ∈ regular ↔ j ∈ regular := p.ofSubtype_apply_mem_iff_mem j
  have hFix (j : Outside) (hj : j ∉ regular) : perm j = j := p.ofSubtype_apply_of_not_mem hj
  have hA (j : Outside) : perm j ∈ A ↔ j ∈ A := by
    by_cases hj : j ∈ regular
    · have haj : j ∉ A := Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase hj)
      have hpa : perm j ∉ A := Finset.disjoint_left.mp disjoint_sides (mem_of_mem_erase ((hReg j).mpr hj))
      exact iff_of_false hpa haj
    · rw [hFix j hj]
  let q : outside ≃g outside := ⟨perm, by
    intro i j
    change outside.Adj (perm i) (perm j) ↔ outside.Adj i j
    simp only [outside_adj_of_sides, hReg, hA]⟩
  have h0 : perm (0 : Outside) = 0 := hFix 0 (by decide)
  have hMap (j : Outside) (hj : j ∈ regular) : perm j ∈ regularPrefix k ↔ j ∈ U := by
    have hElem : p ⟨j, hj⟩ ∈ V ↔ (⟨j, hj⟩ : ↥(regular : Set Outside)) ∈ R := by
      rw [← hp, mem_map_equiv, p.symm_apply_apply]
    change perm j ∈ regularPrefix k ↔ j ∈ U
    rw [p.ofSubtype_apply_of_mem hj]
    simpa only [R, V, mem_subtype] using hElem
  refine ⟨q, ?_⟩
  ext v
  obtain ⟨j, rfl⟩ := perm.surjective v
  change perm j ∈ U.map perm.toEmbedding ↔
    perm j ∈ outsidePrefix k (decide ((0 : Outside) ∈ U))
  rw [mem_map_equiv, perm.symm_apply_apply]
  by_cases hj : j ∈ regular
  · have hP : perm j ≠ 0 := (mem_erase.mp ((hReg j).mpr hj)).1
    simp only [outsidePrefix, decide_eq_true_eq]
    split <;> simp only [mem_insert, hP, false_or, hMap j hj]
  · by_cases hj0 : j = 0
    · subst j
      rw [h0]
      have hN : (0 : Outside) ∉ regularPrefix k := fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl
      by_cases hU0 : (0 : Outside) ∈ U <;> simp [outsidePrefix, hN, hU0]
    · have hN : j ∉ U := fun h => hj (mem_erase.mpr ⟨hj0, hU h⟩)
      have hN' : j ∉ regularPrefix k := fun h => hj (mem_filter.mp h).1
      rw [hFix j hj]
      simp only [outsidePrefix, decide_eq_true_eq]
      split <;> simp [hN, hN', hj0]

theorem mask_size (row : Finset Outside) : rootMaskCode row < 256 := by
  unfold rootMaskCode
  have h := (BitVec.ofBoolListLE (List.ofFn fun j : Outside => decide (j ∈ row))).isLt
  simpa using h

theorem old_anchor (rows : Rows) (O : Finset Old) :
    ∃ p : Equiv.Perm Old,
      (∀ i : Old, p i ∈ O ↔ i ∈ oldPrefix O.card) ∧
      ∀ i j : Old, i ≤ j → (p i ∈ O ↔ p j ∈ O) → rootMaskCode (rows (p i)) ≤ rootMaskCode (rows (p j)) := by
  let key := fun i : Old => rootMaskCode (rows i) + if i ∈ O then 0 else 256
  let p := Tuple.sort key
  let P := univ.filter fun i : Old => p i ∈ O
  have hMono := Tuple.monotone_sort key
  have hFilt : P.map p.toEmbedding = O := by
    ext j
    obtain ⟨i, rfl⟩ := p.surjective j
    simp [P]
  have hCard : P.card = O.card := by rw [← hFilt, card_map]
  have hLower (i j : Old) (hle : i ≤ j) (hj : j ∈ P) : i ∈ P := by
    have hk := hMono hle
    have hj' := (mem_filter.mp hj).2
    change key (p i) ≤ key (p j) at hk
    simp only [key, if_pos hj', Nat.add_zero] at hk
    by_contra hi
    have hi' : p i ∉ O := fun h => hi (mem_filter.mpr ⟨mem_univ _, h⟩)
    rw [if_neg hi'] at hk
    have h := mask_size (rows (p j))
    omega
  have hOCard : O.card ≤ 5 := by simpa using card_le_univ O
  have hP : P = oldPrefix O.card := by
    apply eq_of_subset_of_card_le _ (by rw [hCard, oldPrefix_card hOCard])
    intro i hi
    apply mem_filter.mpr
    refine ⟨mem_univ _, ?_⟩
    by_contra! hBig
    have hNext : i.val + 1 ≤ 5 := Nat.succ_le_of_lt i.isLt
    have hSub : oldPrefix (i.val + 1) ⊆ P := fun j hj => hLower j i (by
      have hl := (mem_filter.mp hj).2
      change j.val ≤ i.val
      omega) hi
    have hle := card_le_card hSub
    rw [oldPrefix_card hNext, hCard] at hle
    omega
  refine ⟨p, fun i => ?_, ?_⟩
  · rw [← hP]
    simp [P]
  · intro i j hle hSame
    have hk := hMono hle
    change key (p i) ≤ key (p j) at hk
    by_cases hi : p i ∈ O
    · simpa [key, hi, hSame.mp hi] using hk
    · have hj := mt hSame.mpr hi
      simpa [key, hi, hj] using hk

end Erdos151.Order67.RootCoverageGroup106
