import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! Finite high-row checks for the two labels in the sole-isolate degree-six branch. -/

namespace Erdos151.Order67

open Finset

/-- A bare high graph on the census labels, together with its low spoke counts. -/
structure DegreeSixLabel where
  mask : Fin 14 → ℕ
  spokes : Fin 14 → ℕ

def degreeSixFirst : DegreeSixLabel where
  mask x := #[4288, 4288, 4864, 4864, 7168, 7168, 3, 3, 12, 12, 48, 48, 63, 0][x.val]?.getD 0
  spokes x := #[6, 6, 6, 6, 6, 6, 7, 7, 7, 7, 7, 7, 4, 8][x.val]?.getD 0

def degreeSixSecond : DegreeSixLabel where
  mask x := #[4160, 4160, 4480, 4480, 4480, 4480, 3, 60, 1596, 2304, 2304, 1536, 63, 0][x.val]?.getD 0
  spokes x := #[7, 7, 6, 6, 6, 6, 7, 5, 4, 7, 7, 7, 4, 8][x.val]?.getD 0

def DegreeSixLabel.neighbors (L : DegreeSixLabel) (x : Fin 14) : Finset (Fin 14) :=
  univ.filter fun y => (L.mask x).testBit y.val

def DegreeSixLabel.grade (L : DegreeSixLabel) (x : Fin 14) : ℕ :=
  (L.neighbors x).card + L.spokes x

def DegreeSixLabel.crossings (L : DegreeSixLabel) (x : Fin 14) (S : Finset (Fin 14)) : ℕ :=
  (L.neighbors x ∩ S).card

def DegreeSixLabel.excess (L : DegreeSixLabel) (x : Fin 14) (S : Finset (Fin 14)) : ℕ :=
  ∑ y ∈ (univ \ S).erase x, (L.crossings y S - 2)

def DegreeSixLabel.shortage (L : DegreeSixLabel) (x : Fin 14) (S : Finset (Fin 14)) : ℕ :=
  ∑ y ∈ (univ \ S).erase x, (2 - L.crossings y S)

def degreeSixFloor : ℕ → ℕ
  | 0 => 52
  | 1 => 63
  | 2 => 74
  | _ + 3 => 84

/-- The high constraints obtained by projecting a grade-nine, width-two bare center. -/
structure DegreeSixRowCandidate (L : DegreeSixLabel) (x : Fin 14) (m : ℕ)
    (S : Finset (Fin 14)) : Prop where
  moves : m ≤ 3
  center_omitted : x ∉ S
  independent : ∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i
  retains : 2 ≤ L.crossings x S + m
  width : S.card ≤ L.crossings x S + 2 * m
  raw : degreeSixFloor m + (9 - m - 2) + L.excess x S ≤
    5 * (9 + m - S.card) + ∑ v ∈ S, L.grade v
  marked : degreeSixFloor m + (9 - m - L.crossings x S) +
    (∑ v ∈ S, (8 - L.spokes v)) + L.shortage x S ≤ 5 * (9 + m) + 28 + S.card

private def independentSupports (L : DegreeSixLabel) :
    List (Fin 14) → List (Finset (Fin 14))
  | [] => [∅]
  | v :: tail =>
    let rest := independentSupports L tail
    rest ++ ((rest.filter fun S => decide (Disjoint S (L.neighbors v))).map (insert v))

private theorem mem_independentSupports (L : DegreeSixLabel) (vertices : List (Fin 14))
    {S : Finset (Fin 14)} (hSub : ∀ v ∈ S, v ∈ vertices)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i) :
    S ∈ independentSupports L vertices := by
  induction vertices generalizing S with
  | nil =>
    have hEmpty : S = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun v hv => by
      simpa using hSub v hv
    simp [independentSupports, hEmpty]
  | cons v tail ih =>
    rw [independentSupports, List.mem_append]
    by_cases hv : v ∈ S
    · have hSubErase (y : Fin 14) (hy : y ∈ S.erase v) : y ∈ tail := by
        rcases List.mem_cons.mp (hSub y (mem_of_mem_erase hy)) with he | ht
        · exact (ne_of_mem_erase hy he).elim
        · exact ht
      have hIndErase (i : Fin 14) (hi : i ∈ S.erase v)
          (j : Fin 14) (hj : j ∈ S.erase v) : j ∉ L.neighbors i :=
        hInd i (mem_of_mem_erase hi) j (mem_of_mem_erase hj)
      have hDis : Disjoint (S.erase v) (L.neighbors v) :=
        Finset.disjoint_left.mpr fun y hy => hInd v hv y (mem_of_mem_erase hy)
      exact Or.inr (List.mem_map.mpr
        ⟨S.erase v, List.mem_filter.mpr ⟨ih hSubErase hIndErase, decide_eq_true hDis⟩,
          insert_erase hv⟩)
    · exact Or.inl (ih (fun y hy => (List.mem_cons.mp (hSub y hy)).resolve_left
        (fun he => hv (he ▸ hy))) hInd)

private def supportsAvoiding (L : DegreeSixLabel) (x : Fin 14) : List (Finset (Fin 14)) :=
  independentSupports L ((List.finRange 14).filter (· != x))

private theorem mem_supportsAvoiding {L : DegreeSixLabel} {x : Fin 14}
    {S : Finset (Fin 14)} (hOut : x ∉ S)
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i) : S ∈ supportsAvoiding L x :=
  mem_independentSupports L _ (fun y hy => by
    have hNe : y ≠ x := fun he => hOut (he ▸ hy)
    simp [hNe]) hInd

/-- The independent supports of a labeled bare high graph. -/
def degreeSixSupports (L : DegreeSixLabel) : List (Finset (Fin 14)) :=
  independentSupports L (List.finRange 14)

theorem mem_degreeSixSupports {L : DegreeSixLabel} {S : Finset (Fin 14)}
    (hInd : ∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i) : S ∈ degreeSixSupports L :=
  mem_independentSupports L _ (fun v _ => List.mem_finRange v) hInd

private def rowArithmetic (L : DegreeSixLabel) (x : Fin 14) (m : ℕ)
    (S : Finset (Fin 14)) : Prop :=
  2 ≤ L.crossings x S + m ∧ S.card ≤ L.crossings x S + 2 * m ∧
    degreeSixFloor m + (9 - m - 2) + L.excess x S ≤
      5 * (9 + m - S.card) + ∑ v ∈ S, L.grade v ∧
    degreeSixFloor m + (9 - m - L.crossings x S) +
      (∑ v ∈ S, (8 - L.spokes v)) + L.shortage x S ≤ 5 * (9 + m) + 28 + S.card

private instance (L : DegreeSixLabel) (x : Fin 14) (m : ℕ) (S : Finset (Fin 14)) :
    Decidable (rowArithmetic L x m S) := by
  unfold rowArithmetic
  infer_instance

/-- Check every independent labeled support at a grade-nine, width-two center. -/
def degreeSixMenuCheck (L : DegreeSixLabel) (x : Fin 14)
    (accept : ℕ → Finset (Fin 14) → Prop) [DecidableRel accept] : Bool :=
  ([0, 1, 2, 3] : List ℕ).all fun m =>
    (supportsAvoiding L x).all fun S =>
      decide (rowArithmetic L x m S → accept m S)

/-- A checked menu contains the projection of any actual candidate. -/
theorem degreeSixMenuCheck_sound {L : DegreeSixLabel} {x : Fin 14}
    {m : ℕ} {S : Finset (Fin 14)} {accept : ℕ → Finset (Fin 14) → Prop} [DecidableRel accept]
    (hCheck : degreeSixMenuCheck L x accept = true) (hRow : DegreeSixRowCandidate L x m S) :
    accept m S := by
  have hm : m ∈ ([0, 1, 2, 3] : List ℕ) := by
    have := hRow.moves
    simp
    omega
  have hMem := mem_supportsAvoiding hRow.center_omitted hRow.independent
  have hAll := List.all_eq_true.mp (List.all_eq_true.mp hCheck m hm) S hMem
  exact (of_decide_eq_true hAll) ⟨hRow.retains, hRow.width, hRow.raw, hRow.marked⟩

def rowCheck (L : DegreeSixLabel) (x : Fin 14) (target : Finset (Fin 14)) : Bool :=
  degreeSixMenuCheck L x (fun m S => m = 2 ∧ S = target)

theorem rowCheck_sound {L : DegreeSixLabel} {x : Fin 14}
    {m : ℕ} {S target : Finset (Fin 14)} (hCheck : rowCheck L x target = true)
    (hRow : DegreeSixRowCandidate L x m S) : m = 2 ∧ S = target :=
  degreeSixMenuCheck_sound hCheck hRow

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem degreeSixFirst_row8 {m : ℕ} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate degreeSixFirst 8 m S) :
    m = 2 ∧ S = {2, 3, 6, 7, 10, 11} :=
  rowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem degreeSixFirst_row10 {m : ℕ} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate degreeSixFirst 10 m S) :
    m = 2 ∧ S = {4, 5, 6, 7, 8, 9} :=
  rowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem degreeSixSecond_row0 {m : ℕ} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate degreeSixSecond 0 m S) :
    m = 2 ∧ S = {6, 7, 9, 10, 12, 13} :=
  rowCheck_sound (by decide +kernel) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem degreeSixSecond_row6 {m : ℕ} {S : Finset (Fin 14)}
    (h : DegreeSixRowCandidate degreeSixSecond 6 m S) :
    m = 2 ∧ S = {0, 1, 7, 8, 11, 13} :=
  rowCheck_sound (by decide +kernel) h

/-- High constraints after independently appending a low vertex to a bare neighborhood.
The move count starts at the enlarged set, with the appended vertex outside the highs. -/
structure DegreeSixLowAppendCandidate (L : DegreeSixLabel) (x : Fin 14) (m : ℕ)
    (S : Finset (Fin 14)) : Prop where
  order : L.grade x + 1 + m ≤ 12
  center_omitted : x ∉ S
  independent : ∀ i ∈ S, ∀ j ∈ S, j ∉ L.neighbors i
  retains : (L.neighbors x).card ≤ L.crossings x S + m
  width : S.card ≤ L.crossings x S + 2 * m
  raw : degreeSixFloor (L.grade x + 1 + m - 9) + (L.grade x - m - 2) + L.excess x S ≤
    5 * (L.grade x + 1 + m - S.card) + ∑ v ∈ S, L.grade v
  marked : degreeSixFloor (L.grade x + 1 + m - 9) + (L.grade x - m - L.crossings x S) +
    (∑ v ∈ S, (8 - L.spokes v)) + L.shortage x S ≤
      5 * (L.grade x + 1 + m) + 28 + S.card

private def appendArithmetic (L : DegreeSixLabel) (x : Fin 14) (m : ℕ)
    (S : Finset (Fin 14)) : Prop :=
  L.grade x + 1 + m ≤ 12 ∧ (L.neighbors x).card ≤ L.crossings x S + m ∧
    S.card ≤ L.crossings x S + 2 * m ∧
    degreeSixFloor (L.grade x + 1 + m - 9) + (L.grade x - m - 2) + L.excess x S ≤
      5 * (L.grade x + 1 + m - S.card) + ∑ v ∈ S, L.grade v ∧
    degreeSixFloor (L.grade x + 1 + m - 9) + (L.grade x - m - L.crossings x S) +
      (∑ v ∈ S, (8 - L.spokes v)) + L.shortage x S ≤
        5 * (L.grade x + 1 + m) + 28 + S.card

private instance (L : DegreeSixLabel) (x : Fin 14) (m : ℕ) (S : Finset (Fin 14)) :
    Decidable (appendArithmetic L x m S) := by
  unfold appendArithmetic
  infer_instance

private def lowAppendCheck (L : DegreeSixLabel) (x : Fin 14) : Bool :=
  ([0, 1, 2] : List ℕ).all fun m =>
    (supportsAvoiding L x).all fun S => decide (¬ appendArithmetic L x m S)

private theorem lowAppendCheck_sound {L : DegreeSixLabel} {x : Fin 14}
    {m : ℕ} {S : Finset (Fin 14)} (hCheck : lowAppendCheck L x = true)
    (hGrade : 9 ≤ L.grade x) (h : DegreeSixLowAppendCandidate L x m S) : False := by
  have hm : m ∈ ([0, 1, 2] : List ℕ) := by
    have hOrder := h.order
    simp
    omega
  have hMem := mem_supportsAvoiding h.center_omitted h.independent
  have hAll := List.all_eq_true.mp (List.all_eq_true.mp hCheck m hm) S hMem
  exact (of_decide_eq_true hAll) ⟨h.order, h.retains, h.width, h.raw, h.marked⟩

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem degreeSixSecond_noLowAppend7 {m : ℕ} {S : Finset (Fin 14)}
    (h : DegreeSixLowAppendCandidate degreeSixSecond 7 m S) : False :=
  lowAppendCheck_sound (by decide +kernel) (by decide) h

set_option maxRecDepth 6000 in
set_option maxHeartbeats 0 in
theorem degreeSixSecond_noLowAppend8 {m : ℕ} {S : Finset (Fin 14)}
    (h : DegreeSixLowAppendCandidate degreeSixSecond 8 m S) : False :=
  lowAppendCheck_sound (by decide +kernel) (by decide) h

end Erdos151.Order67
