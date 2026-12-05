import Order67TriangleFreeAtlasNineCore

/-! A compact arithmetic checker for order-nine insertion isomorphisms. -/
namespace Erdos151.Order67

open Finset SimpleGraph

def atlasNineWordAdj (word a b : Nat) : Bool := word.testBit (9 * min a b + max a b)

theorem atlasNineWordAdj_comm (word a b : Nat) :
    atlasNineWordAdj word a b = atlasNineWordAdj word b a := by
  rw [atlasNineWordAdj, atlasNineWordAdj, min_comm a b, max_comm a b]

def AtlasNineWordAgrees {n : Nat} (G : SimpleGraph (Fin n)) (word : Nat) : Prop :=
  ∀ a b : Fin n, G.Adj a b ↔ a ≠ b ∧ atlasNineWordAdj word a.val b.val = true

def atlasNinePairCheck (n : Nat) (left right : Nat → Nat → Bool) : Bool :=
  (List.range n).all fun a => (List.range a).all fun b => left a b == right a b

theorem atlasNinePairCheck_sound {n : Nat} {left right : Nat → Nat → Bool}
    (hLeft : ∀ a b, left a b = left b a) (hRight : ∀ a b, right a b = right b a)
    (hCheck : atlasNinePairCheck n left right = true) {a b : Nat}
    (ha : a < n) (hb : b < n) (hne : a ≠ b) : left a b = right a b := by
  have hAbove (x y : Nat) (hx : x < n) (hy : y < x) : left x y = right x y := by
    have hRow := (List.all_eq_true.mp hCheck) x (List.mem_range.mpr hx)
    exact beq_iff_eq.mp ((List.all_eq_true.mp hRow) y (List.mem_range.mpr hy))
  rcases lt_or_gt_of_ne hne with h | h
  · rw [hLeft a b, hRight a b]
    exact hAbove b a hb h
  · exact hAbove a b ha h

def atlasNineWordRowCheck (n : Nat) (rows : Array Nat) (word : Nat) : Bool :=
  atlasNinePairCheck n (fun a b => atlasRowBit rows a b || atlasRowBit rows b a)
    (atlasNineWordAdj word)

theorem atlasNineWordRowCheck_sound {n : Nat} {rows : Array Nat} {word : Nat}
    (hCheck : atlasNineWordRowCheck n rows word = true) :
    AtlasNineWordAgrees (atlasGraphOfRows (n := n) rows) word := by
  intro a b
  by_cases h : a = b
  · simp [h, atlasGraphOfRows]
  have hBits := atlasNinePairCheck_sound (fun a b => Bool.or_comm _ _)
    (atlasNineWordAdj_comm word) hCheck a.isLt b.isLt (fun hEq => h (Fin.ext hEq))
  change (a ≠ b ∧ (atlasRowBit rows a.val b.val = true ∨ atlasRowBit rows b.val a.val = true)) ↔ _
  rw [← Bool.or_eq_true, hBits]

def atlasNineTargetWordRowCheck (targetWord : Nat → Nat) (i : Nat)
    (record : Array Nat × Nat) : Bool :=
  (atlasLevel9RowAt i == record.1) && (targetWord i == record.2) &&
    atlasNineWordRowCheck 9 record.1 record.2

def atlasNineTargetWordRowBlock (targetWord : Nat → Nat) (start : Nat)
    (records : Array (Array Nat × Nat)) : Bool :=
  (List.range records.size).all fun k =>
    atlasNineTargetWordRowCheck targetWord (start + k) (records[k]?.getD (#[], 0))

theorem atlasNineTargetWordRowBlock_sound {targetWord : Nat → Nat} {start : Nat}
    {records : Array (Array Nat × Nat)} (hCheck : atlasNineTargetWordRowBlock targetWord start records = true)
    (i : Fin 1897) (hStart : start ≤ i.val) (hEnd : i.val < start + records.size) :
    AtlasNineWordAgrees (atlasGraphAtNine i) (targetWord i.val) := by
  let k := i.val - start
  have hMem : k ∈ List.range records.size := List.mem_range.mpr (by dsimp [k]; omega)
  have hAt := (List.all_eq_true.mp hCheck) k hMem
  rw [show start + k = i.val by dsimp [k]; omega] at hAt
  let row := records[k]?.getD (#[], 0)
  change (((atlasLevel9RowAt i.val == row.1) && (targetWord i.val == row.2)) &&
    atlasNineWordRowCheck 9 row.1 row.2) = true at hAt
  obtain ⟨hPair, hRaw⟩ := Bool.and_eq_true_iff.mp hAt
  obtain ⟨hRow, hWord⟩ := Bool.and_eq_true_iff.mp hPair
  have hRows : (atlasLevel9Rows[i.val]?.getD #[]) = row.1 :=
    (atlasLevel9RowAt_eq_lookup i.val i.isLt).symm.trans (beq_iff_eq.mp hRow)
  change AtlasNineWordAgrees (atlasGraphOfRows (n := 9) (atlasLevel9Rows[i.val]?.getD #[])) (targetWord i.val)
  rw [hRows, beq_iff_eq.mp hWord]
  exact atlasNineWordRowCheck_sound hRaw

def atlasNineInsertionAdj (parent mask a b : Nat) : Bool :=
  if max a b = 8 then mask.testBit (min a b) else atlasNineWordAdj parent a b

theorem atlasNineInsertionAdj_comm (parent mask a b : Nat) :
    atlasNineInsertionAdj parent mask a b = atlasNineInsertionAdj parent mask b a := by
  rw [atlasNineInsertionAdj, atlasNineInsertionAdj, min_comm a b, max_comm a b,
    atlasNineWordAdj_comm parent a b]

theorem atlasNineInsertionAdj_sound {G : SimpleGraph (Fin 8)} {parent : Nat}
    (hParent : AtlasNineWordAgrees G parent) (mask : Nat) (a b : Fin 9) :
    (atlasInsertGraph G (atlasMaskOfNat 8 mask)).Adj a b ↔
      a ≠ b ∧ atlasNineInsertionAdj parent mask a.val b.val = true := by
  cases a using Fin.lastCases with
  | last =>
    cases b using Fin.lastCases with
    | last => simp [atlasInsertGraph]
    | cast b =>
      have hne : (8 : Fin 9) ≠ b.castSucc := by
        intro he
        have hVal := congrArg Fin.val he
        change 8 = b.val at hVal
        omega
      change atlasLastAdj G (atlasMaskOfNat 8 mask) (Fin.last 8) b.castSucc ↔ _
      simp only [atlasLastAdj, Fin.lastCases_last, Fin.lastCases_castSucc]
      simp [atlasMaskOfNat, atlasNineInsertionAdj, hne]
  | cast a =>
    cases b using Fin.lastCases with
    | last =>
      have hne : a.castSucc ≠ (8 : Fin 9) := by
        intro he
        have hVal := congrArg Fin.val he
        change a.val = 8 at hVal
        omega
      change atlasLastAdj G (atlasMaskOfNat 8 mask) a.castSucc (Fin.last 8) ↔ _
      simp only [atlasLastAdj, Fin.lastCases_last, Fin.lastCases_castSucc]
      simp [atlasMaskOfNat, atlasNineInsertionAdj, hne]
    | cast b =>
      have hmax : max a.val b.val ≠ 8 := by omega
      simpa [atlasInsertGraph, atlasLastAdj, atlasNineInsertionAdj, hmax] using hParent a b

def atlasNinePermAt (code a : Nat) : Nat := ((code >>> (4 * a)) &&& 15) % 9

def atlasNinePermutationCheck (forward inverse : Nat) : Bool :=
  (List.range 9).all fun a =>
    atlasNinePermAt inverse (atlasNinePermAt forward a) == a &&
      atlasNinePermAt forward (atlasNinePermAt inverse a) == a

def atlasNinePermutation (forward inverse : Nat)
    (hPerm : atlasNinePermutationCheck forward inverse = true) : Fin 9 ≃ Fin 9 where
  toFun a := ⟨atlasNinePermAt forward a.val, Nat.mod_lt _ (by decide)⟩
  invFun a := ⟨atlasNinePermAt inverse a.val, Nat.mod_lt _ (by decide)⟩
  left_inv a := by
    apply Fin.ext
    have hAt := (List.all_eq_true.mp hPerm) a.val (List.mem_range.mpr a.isLt)
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hAt).1
  right_inv a := by
    apply Fin.ext
    have hAt := (List.all_eq_true.mp hPerm) a.val (List.mem_range.mpr a.isLt)
    exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hAt).2

def atlasNinePackedIsoCheck (parent mask child forward inverse : Nat) : Bool :=
  atlasNinePermutationCheck forward inverse &&
    atlasNinePairCheck 9 (atlasNineInsertionAdj parent mask)
      (fun a b => atlasNineWordAdj child (atlasNinePermAt forward a) (atlasNinePermAt forward b))

theorem atlasNinePackedIsoCheck_sound {G : SimpleGraph (Fin 8)} {T : SimpleGraph (Fin 9)}
    {parent mask child forward inverse : Nat} (hG : AtlasNineWordAgrees G parent)
    (hT : AtlasNineWordAgrees T child)
    (hCheck : atlasNinePackedIsoCheck parent mask child forward inverse = true) :
    Nonempty (insertLastGraph G (atlasMaskOfNat 8 mask) ≃g T) := by
  obtain ⟨hPerm, hAdj⟩ := Bool.and_eq_true_iff.mp hCheck
  let e := atlasNinePermutation forward inverse hPerm
  let f : atlasInsertGraph G (atlasMaskOfNat 8 mask) ≃g T := {
    toEquiv := e
    map_rel_iff' := by
      intro a b
      by_cases h : a = b
      · subst b
        exact ⟨fun h => (T.irrefl h).elim, fun h => ((atlasInsertGraph G _).irrefl h).elim⟩
      have hImages : e a ≠ e b := fun he => h (e.injective he)
      have hBits := atlasNinePairCheck_sound (atlasNineInsertionAdj_comm parent mask)
        (fun x y => atlasNineWordAdj_comm child _ _) hAdj a.isLt b.isLt
        (fun hEq => h (Fin.ext hEq))
      change T.Adj (e a) (e b) ↔ (atlasInsertGraph G (atlasMaskOfNat 8 mask)).Adj a b
      constructor
      · intro ht
        have hBit := ((hT (e a) (e b)).mp ht).2
        exact (atlasNineInsertionAdj_sound hG mask a b).mpr ⟨h, hBits.trans hBit⟩
      · intro hs
        have hBit := ((atlasNineInsertionAdj_sound hG mask a b).mp hs).2
        exact (hT (e a) (e b)).mpr ⟨hImages, hBits.symm.trans hBit⟩ }
  exact ⟨(atlasInsertGraphIso G (atlasMaskOfNat 8 mask)).symm.trans f⟩

def atlasNineMaskHasEdge (word code : Nat) : Bool :=
  (List.range 8).any fun a => code.testBit a &&
    (List.range a).any fun b => code.testBit b && atlasNineWordAdj word a b

theorem atlasNineMaskHasEdge_incompatible {G : SimpleGraph (Fin 8)} {word code : Nat}
    (hWord : AtlasNineWordAgrees G word) (hEdge : atlasNineMaskHasEdge word code = true)
    (hIndependent : AtlasIndependentMask G (atlasMaskOfNat 8 code)) : False := by
  obtain ⟨a, ha, hA⟩ := List.any_eq_true.mp hEdge
  obtain ⟨hABit, hInRow⟩ := Bool.and_eq_true_iff.mp hA
  obtain ⟨b, hb, hB⟩ := List.any_eq_true.mp hInRow
  obtain ⟨hBBit, hWordBit⟩ := Bool.and_eq_true_iff.mp hB
  have hA8 := List.mem_range.mp ha
  have hBA := List.mem_range.mp hb
  let x : Fin 8 := ⟨a, hA8⟩
  let y : Fin 8 := ⟨b, hBA.trans hA8⟩
  have hAdj : G.Adj x y := (hWord x y).mpr ⟨fun he => (ne_of_gt hBA) (congrArg Fin.val he), hWordBit⟩
  exact hIndependent x (mem_filter.mpr ⟨mem_univ _, hABit⟩) y
    (mem_filter.mpr ⟨mem_univ _, hBBit⟩) hAdj

def atlasNineRecordedChild (packed : Nat) : Fin 1897 :=
  ⟨((packed >>> 8) % 2048) % 1897, Nat.mod_lt _ (by decide)⟩

def atlasNineRecordedForward (packed : Nat) : Nat := (packed >>> 19) % (2 ^ 36)
def atlasNineRecordedInverse (packed : Nat) : Nat := packed >>> 55

/-- An invalid mask records the two endpoints of one internal edge. -/
def atlasNineInvalidMaskCheck (parent code packed : Nat) : Bool :=
  let a := packed / 8
  let b := packed % 8
  decide (b < a ∧ a < 8) && code.testBit a && code.testBit b && atlasNineWordAdj parent a b

theorem atlasNineInvalidMaskCheck_sound {parent code packed : Nat}
    (hCheck : atlasNineInvalidMaskCheck parent code packed = true) :
    atlasNineMaskHasEdge parent code = true := by
  let a := packed / 8
  let b := packed % 8
  change (((decide (b < a ∧ a < 8) && code.testBit a) && code.testBit b) &&
    atlasNineWordAdj parent a b) = true at hCheck
  obtain ⟨hPrefix, hWord⟩ := Bool.and_eq_true_iff.mp hCheck
  obtain ⟨hLeft, hBBit⟩ := Bool.and_eq_true_iff.mp hPrefix
  obtain ⟨hRange, hABit⟩ := Bool.and_eq_true_iff.mp hLeft
  obtain ⟨hb, ha⟩ := of_decide_eq_true hRange
  exact List.any_eq_true.mpr ⟨a, List.mem_range.mpr ha,
    Bool.and_eq_true_iff.mpr ⟨hABit,
      List.any_eq_true.mpr ⟨b, List.mem_range.mpr hb, Bool.and_eq_true_iff.mpr ⟨hBBit, hWord⟩⟩⟩⟩

def atlasNineReplayRecord (targetWord : Nat → Nat) (parent code : Nat) (record : Nat × Nat) : Bool :=
  let (packed, childWord) := record
  if packed < 256 then atlasNineInvalidMaskCheck parent code packed
  else (targetWord (atlasNineRecordedChild packed).val == childWord) &&
    atlasNinePackedIsoCheck parent code childWord (atlasNineRecordedForward packed)
      (atlasNineRecordedInverse packed)

#print axioms atlasNinePackedIsoCheck_sound

end Erdos151.Order67
