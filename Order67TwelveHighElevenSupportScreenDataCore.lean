import Order67HighMaskCode
import Order67TwelveHighElevenSupportScreenWitnesses

/-! Checked crossing-shape coverage for the five-by-seven support cut. -/
namespace Erdos151.Order67.TwelveHighEleven.SupportScreen

open Finset

def canonicalRows : List (List Nat) :=
  [[3, 3, 6, 12, 20, 24, 24], [3, 5, 6, 6, 24, 24, 24],
   [3, 5, 6, 10, 20, 24, 24], [3, 5, 10, 10, 20, 20, 24],
   [3, 5, 10, 12, 18, 20, 24], [3, 3, 3, 12, 20, 24, 28],
   [3, 3, 5, 6, 24, 24, 28], [3, 3, 5, 10, 20, 24, 28],
   [3, 3, 5, 12, 20, 24, 26], [3, 3, 5, 12, 22, 24, 24],
   [3, 5, 6, 9, 18, 24, 28], [3, 5, 9, 14, 18, 20, 24]]

def crossBit (r i j : Nat) : Bool :=
  (((canonicalRows[r]?.getD [])[j]?).getD 0).testBit i

private def rowChoice (r : Nat) : Prop :=
  2 ≤ (List.finRange 5).countP (fun i => r.testBit i.val) ∧
    (List.finRange 5).countP (fun i => r.testBit i.val) ≤ 3

private instance (r : Nat) : Decidable (rowChoice r) := by
  unfold rowChoice
  infer_instance

private def choices : List Nat := (List.range 32).filter fun r => decide (rowChoice r)

private def colCount (rows : List Nat) (i : Fin 5) : Nat :=
  rows.countP (fun r => r.testBit i.val)

private theorem colCount_cons (r : Nat) (rows : List Nat) (i : Fin 5) :
    colCount (r :: rows) i = colCount rows i + (r.testBit i.val).toNat := by
  cases h : r.testBit i.val <;> simp [colCount, h]

private def rawRows : Nat → Nat → (Fin 5 → Nat) → List (List Nat)
  | 0, _, counts => if ∀ i, counts i = 0 then [[]] else []
  | n + 1, prev, counts =>
    choices.flatMap fun r =>
      if prev ≤ r ∧ ∀ i : Fin 5, (r.testBit i.val).toNat ≤ counts i then
        (rawRows n r (fun i => counts i - (r.testBit i.val).toNat)).map (r :: ·)
      else []

private theorem row_mem_rawRows (rows : List Nat) (prev : Nat) (counts : Fin 5 → Nat)
    (hSorted : rows.Pairwise (· ≤ ·)) (hPrev : ∀ r ∈ rows, prev ≤ r)
    (hLegal : ∀ r ∈ rows, r < 32 ∧ rowChoice r)
    (hCount : ∀ i, colCount rows i = counts i) :
    rows ∈ rawRows rows.length prev counts := by
  induction rows generalizing prev counts with
  | nil =>
    have hc : ∀ i, counts i = 0 := fun i => (hCount i).symm
    simp [rawRows, hc]
  | cons r rows ih =>
    have hSat (i : Fin 5) : (r.testBit i.val).toNat ≤ counts i := by
      rw [← hCount i, colCount_cons]
      omega
    have hr := hLegal r (by simp)
    have hChoice : r ∈ choices := by
      simp [choices, hr.1, hr.2]
    have hrPrev := hPrev r (by simp)
    have hPair := List.pairwise_cons.mp hSorted
    simp only [List.length_cons, rawRows]
    refine List.mem_flatMap.mpr ⟨r, hChoice, ?_⟩
    rw [if_pos ⟨hrPrev, hSat⟩]
    refine List.mem_map.mpr ⟨rows, ih r _ hPair.2 hPair.1
      (fun a ha => hLegal a (by simp [ha])) ?_, rfl⟩
    intro i
    have hi := hCount i
    rw [colCount_cons] at hi
    omega

def modeCounts (small : Bool) (i : Fin 5) : Nat :=
  if small && i == 0 then 2 else 3

theorem rowMask_count (S : Finset (Fin 5)) :
    (List.finRange 5).countP (fun i => (rootMaskCode S).testBit i.val) = S.card := by
  rw [List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  congr 1
  ext i
  simp

private def rowsOf (r : List Nat) (w : Fin 7) : Nat := r[w.val]?.getD 0

private def rowKey (r : List Nat) : Nat := r.foldr (fun x k => x + 32 * k) 0

private def findWitness (key : Nat) : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | n + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      let item := crossingWitnesses[mid]?.getD (0, 0)
      if key = item.1 then item.2
      else if key < item.1 then findWitness key n lo mid
      else findWitness key n (mid + 1) hi
    else 0

private def witnessOf (r : List Nat) : Nat :=
  findWitness (rowKey r) 10 0 crossingWitnesses.size

def witnessIndex (code : Nat) : Nat := code % 16

private def colAt (code : Nat) (i : Fin 5) : Fin 5 :=
  ⟨((code / 16) / 8 ^ i.val % 8) % 5, Nat.mod_lt _ (by decide)⟩

private def rowAt (code : Nat) (i : Fin 7) : Fin 7 :=
  ⟨((code / (16 * 8 ^ 5)) / 8 ^ i.val % 8) % 7, Nat.mod_lt _ (by decide)⟩

private def validWitness (r : List Nat) (code : Nat) : Prop :=
  witnessIndex code < canonicalRows.length ∧
    (∀ x y : Fin 5, colAt code x = colAt code y → x = y) ∧
    (∀ x y : Fin 7, rowAt code x = rowAt code y → x = y) ∧
    ∀ (i : Fin 5) (w : Fin 7),
      crossBit (witnessIndex code) i.val w.val =
        (rowsOf r (rowAt code w)).testBit (colAt code i).val

private instance (r : List Nat) (code : Nat) : Decidable (validWitness r code) := by
  unfold validWitness
  infer_instance

private def firstRows (small : Bool) (r : Nat) : List (List Nat) :=
  if 0 ≤ r ∧ ∀ i : Fin 5, (r.testBit i.val).toNat ≤ modeCounts small i then
    (rawRows 6 r (fun i => modeCounts small i - (r.testBit i.val).toNat)).map (r :: ·)
  else []

def checkCrossingChunk (small : Bool) (r : Fin 32) : Bool :=
  if rowChoice r.val then
    (firstRows small r.val).all (fun rows => decide (validWitness rows (witnessOf rows)))
  else true

def checkCrossingSubchunk (small : Bool) (r s : Fin 32) : Bool :=
  let counts := fun i : Fin 5 => modeCounts small i - (r.val.testBit i.val).toNat
  if rowChoice r.val ∧ rowChoice s.val ∧ 0 ≤ r.val ∧
      (∀ i : Fin 5, (r.val.testBit i.val).toNat ≤ modeCounts small i) ∧
      r.val ≤ s.val ∧ ∀ i : Fin 5, (s.val.testBit i.val).toNat ≤ counts i then
    (rawRows 5 s.val (fun i => counts i - (s.val.testBit i.val).toNat)).all
      (fun tail => let rows := r.val :: s.val :: tail
        decide (validWitness rows (witnessOf rows)))
  else true

theorem checkCrossingChunk_of_subchunks (small : Bool) (r : Fin 32)
    (hSub : ∀ s, checkCrossingSubchunk small r s = true) :
    checkCrossingChunk small r = true := by
  let counts := fun i : Fin 5 => modeCounts small i - (r.val.testBit i.val).toNat
  unfold checkCrossingChunk
  split
  · rename_i hr
    unfold firstRows
    split
    · rename_i hSpend
      apply List.all_eq_true.mpr
      intro rows hRows
      obtain ⟨tail, hTail, rfl⟩ := List.mem_map.mp hRows
      change tail ∈ choices.flatMap (fun s =>
        if r.val ≤ s ∧ ∀ i : Fin 5, (s.testBit i.val).toNat ≤ counts i then
          (rawRows 5 s (fun i => counts i - (s.testBit i.val).toNat)).map (s :: ·)
        else []) at hTail
      obtain ⟨s, hs, hTail⟩ := List.mem_flatMap.mp hTail
      have hsValid : s < 32 ∧ rowChoice s := by simpa [choices] using hs
      by_cases hsSpend : r.val ≤ s ∧ ∀ i : Fin 5, (s.testBit i.val).toNat ≤ counts i
      · rw [if_pos hsSpend] at hTail
        obtain ⟨remaining, hRemaining, rfl⟩ := List.mem_map.mp hTail
        have hCheck := hSub ⟨s, hsValid.1⟩
        unfold checkCrossingSubchunk at hCheck
        rw [if_pos ⟨hr, hsValid.2, hSpend.1, hSpend.2, hsSpend.1, hsSpend.2⟩] at hCheck
        exact List.all_eq_true.mp hCheck remaining hRemaining
      · simp [hsSpend] at hTail
    · rfl
  · rfl

private theorem colCount_ofFn (r : Fin 7 → Nat) (i : Fin 5) :
    colCount (List.ofFn r) i = (univ.filter fun w => (r w).testBit i.val = true).card := by
  rw [colCount, List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange _).filter _), List.toFinset_filter,
    List.toFinset_finRange]
  rfl

/-- Every legal crossing table is one of the listed shapes after row and column relabeling. -/
theorem crossing_shape_coverage_of_chunks
    (hChunks : ∀ small r, checkCrossingChunk small r = true) (rows : Fin 7 → Nat) (small : Bool)
    (hSorted : Monotone rows) (hRange : ∀ w, rows w < 32)
    (hRow : ∀ w, 2 ≤ (List.finRange 5).countP (fun i => (rows w).testBit i.val) ∧
      (List.finRange 5).countP (fun i => (rows w).testBit i.val) ≤ 3)
    (hCols : ∀ i, (univ.filter fun w => (rows w).testBit i.val = true).card = modeCounts small i) :
    ∃ r < canonicalRows.length, ∃ (p : Equiv.Perm (Fin 5)) (q : Equiv.Perm (Fin 7)),
      ∀ (i : Fin 5) (w : Fin 7), crossBit r i.val w.val = (rows (q w)).testBit (p i).val := by
  let list := List.ofFn rows
  have hFound : list ∈ rawRows 7 0 (modeCounts small) := by
    have hLength : list.length = 7 := by simp [list]
    rw [← hLength]
    apply row_mem_rawRows list 0 (modeCounts small)
    · exact (List.sortedLE_ofFn_iff.mpr hSorted).pairwise
    · exact fun _ _ => Nat.zero_le _
    · intro r hr
      obtain ⟨w, rfl⟩ := List.mem_ofFn.mp hr
      exact ⟨hRange w, hRow w⟩
    · intro i
      exact (colCount_ofFn rows i).trans (hCols i)
  change list ∈ choices.flatMap (firstRows small) at hFound
  obtain ⟨r, hr, hTail⟩ := List.mem_flatMap.mp hFound
  have hrValid : r < 32 ∧ rowChoice r := by simpa [choices] using hr
  have hCheck := hChunks small ⟨r, hrValid.1⟩
  change (if rowChoice r then
    (firstRows small r).all (fun rows => decide (validWitness rows (witnessOf rows)))
    else true) = true at hCheck
  rw [if_pos hrValid.2] at hCheck
  have hWitness := of_decide_eq_true (List.all_eq_true.mp hCheck list hTail)
  obtain ⟨hIndex, hCol, hRow, hBit⟩ := hWitness
  let p : Equiv.Perm (Fin 5) := Equiv.ofBijective (colAt (witnessOf list))
    ⟨hCol, Finite.surjective_of_injective hCol⟩
  let q : Equiv.Perm (Fin 7) := Equiv.ofBijective (rowAt (witnessOf list))
    ⟨hRow, Finite.surjective_of_injective hRow⟩
  refine ⟨witnessIndex (witnessOf list), hIndex, p, q, ?_⟩
  intro i w
  let v := rowAt (witnessOf list) w
  have hGet : rowsOf list v = rows v := by
    dsimp only [rowsOf, list]
    rw [List.getElem?_ofFn, dif_pos v.isLt] <;> rfl
  change crossBit (witnessIndex (witnessOf list)) i.val w.val =
    (rows v).testBit (colAt (witnessOf list) i).val
  rw [← hGet]
  exact hBit i w

end Erdos151.Order67.TwelveHighEleven.SupportScreen
