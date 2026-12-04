import Order67RootCoverageGroup106Prefix

/-! Prefix search over old-row masks for fixed selected blocks. -/
namespace Erdos151.Order67.RootCoverageGroup106

open Finset SimpleGraph
open RootCoverageCircuit (Old Outside Vertex Rows graph neighbors rowsOfMasks)
open RootCoverageGroup398 (rootVertex oldVertex outsideVertex oldSelected outsideSelected attachments)

def decodeRow (m : Nat) : Finset Outside := univ.filter fun j => m.testBit j.val

@[simp] theorem decode_code (r : Finset Outside) : decodeRow (rootMaskCode r) = r := by
  ext j
  simp [decodeRow]

def maskMenu : List Nat := (List.range 256).filter fun m =>
  let r := decodeRow m
  decide (r.card ≤ 4 ∧ ∀ j ∈ r, ∀ k ∈ r, ¬ outside.Adj j k)

def codeRows (masks : List Nat) : Rows := fun i => decodeRow (masks[i.val]?.getD 0)

def prefixOK (i : Nat) (U : Finset Outside) (p : List Nat) : Bool :=
  let k := p.length
  let rows := codeRows p
  decide ((∀ j : Outside, attachments rows (oldPrefix k) j ≤ outsideCap j) ∧ prefixPrice rows i U k ≤ 4)

def appendOK (i : Nat) (U : Finset Outside) (p : List Nat) (m : Nat) : Bool :=
  decide (p.length < i → Disjoint (decodeRow m) U) &&
    (decide (p.length = i) || p.getLast?.all fun prev => decide (prev ≤ m)) &&
    prefixOK i U (p ++ [m])

def prefixLevel (i : Nat) (U : Finset Outside) : Nat → List (List Nat)
  | 0 => [[]]
  | k + 1 => (prefixLevel i U k).flatMap fun p =>
      (maskMenu.filter (appendOK i U p)).map fun m => p ++ [m]

structure AnchoredPattern (i : Nat) (U : Finset Outside) (rows : Rows) : Prop where
  degree : ∀ v, (neighbors outside rows v).card ≤ 5
  independent : ∀ v, ∀ j ∈ rows v, ∀ k ∈ rows v, ¬ outside.Adj j k
  order : ∀ v w : Old, v ≤ w → (v.val < i ↔ w.val < i) → rootMaskCode (rows v) ≤ rootMaskCode (rows w)
  miss : ∀ v : Old, v.val < i → Disjoint (rows v) U
  price : ∀ k : Nat, prefixPrice rows i U k ≤ 4

theorem codeRows_take (rows : Rows) (k : Nat) (v : Old) (hv : v.val < k) :
    codeRows ((List.ofFn (rootMaskCode ∘ rows)).take k) v = rows v := by
  simp only [codeRows, List.getElem?_take_of_lt hv, List.getElem?_ofFn, v.isLt, ↓reduceDIte,
    Function.comp_apply, Option.getD_some, decode_code]

theorem anchored_pattern_in_level {rows : Rows} {i : Nat} {U : Finset Outside}
    (h : AnchoredPattern i U rows) {k : Nat} (hk : k ≤ 5) :
    (List.ofFn (rootMaskCode ∘ rows)).take k ∈ prefixLevel i U k := by
  let codes := List.ofFn (rootMaskCode ∘ rows)
  change codes.take k ∈ prefixLevel i U k
  induction k with
  | zero => simp [prefixLevel]
  | succ k ih =>
    have hk5 : k < 5 := by omega
    let p := codes.take k
    let v : Old := ⟨k, hk5⟩
    let m := rootMaskCode (rows v)
    have hLen : codes.length = 5 := by simp [codes]
    have hp : p.length = k := by simp [p, hLen, Nat.min_eq_left (show k ≤ 5 by omega)]
    have hTake : codes.take (k + 1) = p ++ [m] := by
      rw [List.take_succ_eq_append_getElem (show k < codes.length by omega)]
      simp only [p, m, v, codes, List.getElem_ofFn, Function.comp_apply]
    have hM : m ∈ maskMenu := by
      have hd := h.degree (oldVertex v)
      rw [degree_old] at hd
      have hw : (rows v).card ≤ 4 := by omega
      simpa only [maskMenu, List.mem_filter, List.mem_range, m, decode_code, decide_eq_true_eq] using
        And.intro (mask_size (rows v)) (And.intro hw (h.independent v))
    have hSorted : (decide (p.length = i) || p.getLast?.all (fun prev => decide (prev ≤ m))) = true := by
      by_cases hkI : k = i
      · simp [hp, hkI]
      · rw [hp, decide_eq_false hkI, Bool.false_or]
        by_cases hZero : k = 0
        · simp [p, hZero]
        · have hPrev : k - 1 < 5 := by omega
          let u : Old := ⟨k - 1, hPrev⟩
          have hLast : p.getLast? = some (rootMaskCode (rows u)) := by
            simp only [p, List.getLast?_take, hZero, if_false, codes, List.getElem?_ofFn, hPrev,
              ↓reduceDIte, Option.some_or, Function.comp_apply, u]
          have hLe : u ≤ v := by change k - 1 ≤ k; omega
          have hSame : u.val < i ↔ v.val < i := by change k - 1 < i ↔ k < i; omega
          rw [hLast, Option.all_some]
          exact decide_eq_true (h.order u v hLe hSame)
    have hCost : prefixOK i U (p ++ [m]) = true := by
      have hL : (p ++ [m]).length = k + 1 := by simp [hp]
      have hAgree (j : Old) (hj : j.val < k + 1) : codeRows (p ++ [m]) j = rows j := by
        rw [← hTake]
        exact codeRows_take rows (k + 1) j hj
      rw [prefixOK, hL]
      apply decide_eq_true
      constructor
      · intro j
        have hh : attachments (codeRows (p ++ [m])) (oldPrefix (k + 1)) j =
            attachments rows (oldPrefix (k + 1)) j := by
          unfold attachments
          congr 1
          ext w
          simp only [mem_filter]
          constructor <;> rintro ⟨hw, hp⟩ <;> exact ⟨hw, by
            simpa only [hAgree w (mem_filter.mp hw).2] using hp⟩
        rw [hh]
        exact attachment_le rows h.degree (oldPrefix (k + 1)) j
      · rw [prefixPrice_congr hAgree]
        exact h.price (k + 1)
    have hMiss : p.length < i → Disjoint (decodeRow m) U := by
      rw [hp]
      simpa only [m, decode_code] using h.miss v
    rw [hTake, prefixLevel]
    refine List.mem_flatMap.mpr ⟨p, ih (by omega), List.mem_map.mpr ⟨m, ?_, rfl⟩⟩
    exact List.mem_filter.mpr ⟨hM, by simp only [appendOK, decide_eq_true hMiss, hSorted, hCost, Bool.and_self]⟩

theorem anchored_pattern_in_search {rows : Rows} {i : Nat} {U : Finset Outside}
    (h : AnchoredPattern i U rows) : List.ofFn (rootMaskCode ∘ rows) ∈ prefixLevel i U 5 := by
  have hm := anchored_pattern_in_level h (show 5 ≤ 5 by rfl)
  rwa [List.take_of_length_le (by simp)] at hm

end Erdos151.Order67.RootCoverageGroup106
