import Order67RootCoverageGates
import Order67RootMaskOrbit
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! The rooted coverage circuit for five old neighbors and eight outside vertices. -/

namespace Erdos151.Order67.RootCoverageCircuit

open Finset SimpleGraph Std.Sat
open scoped BigOperators

abbrev Old := Fin 5
abbrev Outside := Fin 8
abbrev Vertex := Fin 14
abbrev Rows := Old → Finset Outside

def rowsOfMasks (masks : Old → Nat) : Rows := fun i => univ.filter fun j => (masks i).testBit j.val

section Topology

variable (B : SimpleGraph Outside) [DecidableRel B.Adj]

/-- The decidable outside adjacency used by every constant edge gate. -/
def outsideEdge (i j : Outside) : Bool := decide (B.Adj i j)

def graph (rows : Rows) : SimpleGraph Vertex := rootMaskFinGraph B rows

instance (rows : Rows) : DecidableRel (graph B rows).Adj :=
  inferInstanceAs (DecidableRel (rootMaskFinGraph B rows).Adj)

def neighbors (rows : Rows) (i : Vertex) : Finset Vertex := univ.filter ((graph B rows).Adj i)

private def each (n : Nat) (f : Fin n → List α) : List α := (List.finRange n).flatMap f

private def sides : List Bool := [false, true]

private theorem mem_sides (side : Bool) : side ∈ sides := by cases side <;> decide

inductive Primary where
  | one
  | edge (i : Old) (j : Outside)
  | chosen (side : Bool) (i : Vertex)
  | degree (i : Vertex) (k : Fin 2)
  | hit (side : Bool) (i j : Vertex)
  | contact (side : Bool) (i : Vertex) (k : Fin 2)
  | deficit (side : Bool) (i : Vertex) (k : Fin 2)
  | shortage (side : Bool) (i : Vertex) (k : Fin 2)
  | agreement (i : Fin 4) (j : Outside)
  | sameAbove (i : Fin 4) (k : Fin 9)
  | rank (r : Fin 7)
  deriving BEq, ReflBEq, LawfulBEq

def primaries : List Primary :=
  [.one] ++ each 5 (fun i => (List.finRange 8).map (.edge i)) ++
    each 14 (fun i => (List.finRange 2).map (.degree i)) ++
    sides.flatMap (fun side => each 14 (fun i =>
      [.chosen side i] ++ (List.finRange 14).map (.hit side i) ++
      (List.finRange 2).map (.contact side i) ++ (List.finRange 2).map (.deficit side i) ++
      (List.finRange 2).map (.shortage side i))) ++
    each 4 (fun i => (List.finRange 8).map (.agreement i) ++ (List.finRange 9).map (.sameAbove i)) ++
    (List.finRange 7).map .rank

theorem primary_mem (p : Primary) : p ∈ primaries := by
  cases p <;> simp [primaries, each, List.mem_flatMap, mem_sides]

@[irreducible] def number (p : Primary) : Nat := primaries.idxOf p + 1

def base : Nat := primaries.length

theorem number_le_base (p : Primary) : number p ≤ base := by
  unfold number base
  exact Nat.succ_le_of_lt (List.idxOf_lt_length_iff.mpr (primary_mem p))

def lit (p : Primary) (sign : Bool := true) : Literal Nat := (number p, sign)

def numberedAssignment (values : Primary → Bool) (id : Nat) : Bool :=
  (primaries[id - 1]?).elim false values

@[simp] theorem numberedAssignment_number (values : Primary → Bool) (p : Primary) :
    numberedAssignment values (number p) = values p := by
  simp [numberedAssignment, number, List.getElem?_idxOf (primary_mem p)]

@[simp] theorem value_lit (values : Primary → Bool) (p : Primary) (sign : Bool) :
    literalValue (numberedAssignment values) (lit p sign) = (values p == sign) := by
  simp [literalValue, lit]

def edgeLit (i j : Vertex) : Literal Nat :=
  match rootMaskLabelEquiv 5 8 i, rootMaskLabelEquiv 5 8 j with
  | none, some (.inl _) | some (.inl _), none => lit .one
  | some (.inl a), some (.inr b) | some (.inr b), some (.inl a) => lit (.edge a b)
  | some (.inr a), some (.inr b) => lit .one (outsideEdge B a b)
  | _, _ => lit .one false

theorem edgeLit_le_base (i j : Vertex) : (edgeLit B i j).1 ≤ base := by
  unfold edgeLit
  split <;> exact number_le_base _

def vertexLits (side : Bool) : List (Literal Nat) := (List.finRange 14).map fun i => lit (.chosen side i)

def oldLits (side : Bool) : List (Literal Nat) :=
  (List.finRange 5).map fun i => lit (.chosen side (Fin.castAdd 8 i).castSucc)

def outsideLits (side : Bool) : List (Literal Nat) :=
  (List.finRange 8).map fun i => lit (.chosen side (Fin.natAdd 5 i).castSucc)

def costLits (side : Bool) : List (Literal Nat) := each 14 fun i =>
  [lit (.deficit side i 0), lit (.deficit side i 1)] ++
    if side && i == 13 then [] else [lit (.shortage side i 0), lit (.shortage side i 1)]

/-- `false` denotes the global XII witness; `true` denotes the root witness. -/
def rootRanks : Fin 7 → Nat × Nat × Nat :=
  ![(5, 0, 10), (4, 2, 4), (5, 1, 5), (5, 2, 5), (4, 4, 0), (5, 3, 1), (5, 4, 1)]

def gates : List RootCoverageGate :=
  [.constant (lit .one) true] ++
  each 14 (fun i => each 2 fun k =>
    [.threshold (lit (.degree i k)) ((List.finRange 14).map (edgeLit B i)) (k.val + 3)]) ++
  sides.flatMap (fun side => each 14 fun i =>
    each 14 (fun j => [.conjunction (lit (.hit side i j)) [edgeLit B i j, lit (.chosen side j)]]) ++
    each 2 (fun k =>
      [.threshold (lit (.contact side i k))
        ((List.finRange 14).map fun j => lit (.hit side i j)) (k.val + 1),
       .conjunction (lit (.deficit side i k)) [lit (.chosen side i), lit (.degree i k)],
       .conjunction (lit (.shortage side i k)) [lit (.chosen side i) false, lit (.contact side i k) false]])) ++
  each 4 (fun i => .constant (lit (.sameAbove i 8)) true :: each 8 fun j =>
    [.agreement (lit (.agreement i j)) (lit (.edge i.castSucc j)) (lit (.edge i.succ j)),
     .conjunction (lit (.sameAbove i j.castSucc)) [lit (.agreement i j), lit (.sameAbove i j.succ)]])

def independenceClauses (side : Bool) : List (CNF.Clause Nat) := each 14 fun i => each 14 fun j =>
  [[lit (.chosen side i) false, lit (.chosen side j) false, coverageNeg (edgeLit B i j)]]

def sortingClauses : List (CNF.Clause Nat) := each 4 fun i => each 8 fun j =>
  [[lit (.sameAbove i j.succ) false, lit (.edge i.castSucc j) false, lit (.edge i.succ j)]]

def rowClauses : List (CNF.Clause Nat) := each 5 fun i => each 8 fun j => each 8 fun k =>
  if outsideEdge B j k then [[lit (.edge i j) false, lit (.edge i k) false]] else []

def blockerPattern (rows : Old → Nat) : List (Literal Nat) :=
  each 5 fun i => (List.finRange 8).map fun j => lit (.edge i j) ((rows i).testBit j.val)

def plainClauses (blockers : List (Old → Nat)) : List (CNF.Clause Nat) :=
  rowClauses B ++ independenceClauses B false ++ independenceClauses B true ++ sortingClauses ++
  [[lit (.chosen true 13) false], (List.finRange 7).map fun r => lit (.rank r)] ++
  blockers.map (fun rows => (blockerPattern rows).map coverageNeg)

def requests : List SequentialRequest :=
  (List.finRange 14).map (fun i => ⟨(List.finRange 14).map (edgeLit B i), 5, none⟩) ++
  [⟨vertexLits false, 12, none⟩, ⟨(vertexLits false).map coverageNeg, 8, none⟩,
   ⟨costLits false, 4, none⟩] ++
  each 7 fun r => coverageExactCount (oldLits true) (rootRanks r).1 (lit (.rank r)) ++
    coverageExactCount (outsideLits true) (rootRanks r).2.1 (lit (.rank r)) ++
    [⟨costLits true, (rootRanks r).2.2, some (lit (.rank r))⟩]

/-- All literals and auxiliary variables come from the Lean gate compiler. -/
def formula (blockers : List (Old → Nat)) : CNF Nat :=
  rootCoverageFormula (gates B) (plainClauses B blockers) (requests B) base

/-- An image certificate, with the old ordering mapping image coordinates
back to representative coordinates. -/
structure Blocker (count : Nat) where
  representative : Fin count
  outsidePerm : Outside → Outside
  oldOrder : Old → Old

def Blocker.rows {count : Nat} (representatives : Fin count → Rows) (b : Blocker count) : Rows :=
  fun i => (representatives b.representative (b.oldOrder i)).image b.outsidePerm

def Blocker.approved {count : Nat} (b : Blocker count) : Bool :=
  decide ((∀ i j, b.outsidePerm i = b.outsidePerm j → i = j) ∧
    (∀ i j, b.oldOrder i = b.oldOrder j → i = j) ∧
    (∀ i j, outsideEdge B (b.outsidePerm i) (b.outsidePerm j) = outsideEdge B i j))

/-- Each approved image is isomorphic to its indicated representative.
The checker places no completeness requirement on the supplied permutations. -/
theorem Blocker.represents {count : Nat} (representatives : Fin count → Rows)
    (b : Blocker count) (hb : Blocker.approved B b = true) :
    Nonempty (graph B (representatives b.representative) ≃g graph B (Blocker.rows representatives b)) := by
  obtain ⟨hOut, hOld, hAdj⟩ := of_decide_eq_true hb
  let q := Equiv.ofBijective b.outsidePerm ⟨fun _ _ => hOut _ _,
    Finite.surjective_of_injective (fun _ _ => hOut _ _)⟩
  let p := Equiv.ofBijective b.oldOrder ⟨fun _ _ => hOld _ _,
    Finite.surjective_of_injective (fun _ _ => hOld _ _)⟩
  let e : B ≃g B := {
    toEquiv := q
    map_rel_iff' := by
      intro i j
      change B.Adj (b.outsidePerm i) (b.outsidePerm j) ↔ B.Adj i j
      exact decide_eq_decide.mp (hAdj i j) }
  refine ⟨rootMaskFinGraphIso e p.symm ?_⟩
  intro i
  have hOld' : b.oldOrder (p.symm i) = i := p.apply_symm_apply i
  ext j
  simp only [Blocker.rows, hOld', mem_map, mem_image]
  rfl

/-- The explicit finite representatives and the images to block. -/
structure Catalogue where
  count : Nat
  representatives : Fin count → Rows
  blockers : List (Blocker count)

def Catalogue.patterns (catalogue : Catalogue) : List (Old → Nat) :=
  catalogue.blockers.map fun b => rootMaskCode ∘ Blocker.rows catalogue.representatives b

def Catalogue.approved (catalogue : Catalogue) : Bool :=
  catalogue.blockers.all (Blocker.approved B)

/-- The exact numbered CNF for a given topology and blocker catalogue. -/
def catalogueFormula (catalogue : Catalogue) : CNF Nat :=
  formula B catalogue.patterns

def oldCount (S : Finset Vertex) : Nat :=
  (univ.filter fun i : Old => (Fin.castAdd 8 i).castSucc ∈ S).card

def outsideCount (S : Finset Vertex) : Nat :=
  (univ.filter fun i : Outside => (Fin.natAdd 5 i).castSucc ∈ S).card

def spokeDeficit (h : Nat) : Nat := 7 - (if h < 3 then 7 else if h < 4 then 6 else 5)

def cost (rows : Rows) (side : Bool) (S : Finset Vertex) : Nat :=
  (∑ i ∈ S, spokeDeficit (neighbors B rows i).card) +
    ∑ j ∈ (univ \ S).filter (fun i => side = false ∨ i ≠ 13), (2 - (S ∩ neighbors B rows j).card)

@[simp] theorem global_cost (rows : Rows) (S : Finset Vertex) :
    cost B rows false S = (∑ i ∈ S, spokeDeficit (neighbors B rows i).card) +
      ∑ j ∈ univ \ S, (2 - (S ∩ neighbors B rows j).card) := by
  simp [cost]

/-- The graph conditions are separate from the numerical CNF layout. -/
structure Witnesses (rows : Rows) (selected : Bool → Finset Vertex) (rank : Fin 7) : Prop where
  degree : ∀ i, (neighbors B rows i).card ≤ 5
  independentRows : ∀ i, ∀ j ∈ rows i, ∀ k ∈ rows i, ¬ B.Adj j k
  sorted : Monotone (rootMaskCode ∘ rows)
  independent : ∀ side, ∀ i ∈ selected side, ∀ j ∈ selected side, ¬ (graph B rows).Adj i j
  globalLower : 6 ≤ (selected false).card
  globalUpper : (selected false).card ≤ 12
  globalCost : cost B rows false (selected false) ≤ 4
  rootOmitted : 13 ∉ selected true
  rootOld : oldCount (selected true) = (rootRanks rank).1
  rootOutside : outsideCount (selected true) = (rootRanks rank).2.1
  rootCost : cost B rows true (selected true) ≤ (rootRanks rank).2.2

private def edgeBit (rows : Rows) (i j : Vertex) : Bool := decide ((graph B rows).Adj i j)

private def countCrossings (rows : Rows) (S : Finset Vertex) (i : Vertex) : Nat :=
  (S ∩ neighbors B rows i).card

private def value (rows : Rows) (selected : Bool → Finset Vertex) (rank : Fin 7) : Primary → Bool
  | .one => true
  | .edge i j => decide (j ∈ rows i)
  | .chosen side i => decide (i ∈ selected side)
  | .degree i k => decide (k.val + 3 ≤ (neighbors B rows i).card)
  | .hit side i j => edgeBit B rows i j && decide (j ∈ selected side)
  | .contact side i k => decide (k.val + 1 ≤ countCrossings B rows (selected side) i)
  | .deficit side i k => decide (i ∈ selected side) && decide (k.val + 3 ≤ (neighbors B rows i).card)
  | .shortage side i k => decide (i ∉ selected side) && decide (countCrossings B rows (selected side) i < k.val + 1)
  | .agreement i j => decide (j ∈ rows i.castSucc) == decide (j ∈ rows i.succ)
  | .sameAbove i k => decide (∀ j : Outside, k.val ≤ j.val → (j ∈ rows i.castSucc ↔ j ∈ rows i.succ))
  | .rank r => decide (r = rank)

private abbrev assignment (rows : Rows) (selected : Bool → Finset Vertex) (rank : Fin 7) : Nat → Bool :=
  numberedAssignment (value B rows selected rank)

private theorem edgeLit_value (rows : Rows) (selected : Bool → Finset Vertex) (rank : Fin 7)
    (i j : Vertex) : literalValue (assignment B rows selected rank) (edgeLit B i j) = edgeBit B rows i j := by
  change literalValue (assignment B rows selected rank) (edgeLit B i j) =
    decide ((rootMaskGraph B rows).Adj (rootMaskLabelEquiv 5 8 i) (rootMaskLabelEquiv 5 8 j))
  unfold edgeLit
  generalize rootMaskLabelEquiv 5 8 i = u
  generalize rootMaskLabelEquiv 5 8 j = v
  rcases u with _ | (_ | _) <;> rcases v with _ | (_ | _) <;> simp [value] <;>
    first | rfl | trivial | exact id

private theorem count_finRange {n : Nat} (a : Nat → Bool) (f : Fin n → Literal Nat)
    (P : Fin n → Prop) [DecidablePred P] (h : ∀ i, literalValue a (f i) = decide (P i)) :
    ((List.finRange n).map f).countP (literalValue a) = (univ.filter P).card := by
  rw [List.countP_map]
  simp only [Function.comp_def, h]
  simpa only [List.toFinset_finRange] using (List.nodup_finRange n).card_eq_countP (P := P) |>.symm

private theorem vertex_count (rows : Rows) (selected : Bool → Finset Vertex) (rank : Fin 7) (side : Bool) :
    (vertexLits side).countP (literalValue (assignment B rows selected rank)) = (selected side).card := by
  unfold vertexLits
  rw [count_finRange _ _ (fun i => i ∈ selected side) (by intro i; simp [value])]
  simp

private theorem edge_count (rows : Rows) (selected : Bool → Finset Vertex) (rank : Fin 7) (i : Vertex) :
    ((List.finRange 14).map (edgeLit B i)).countP (literalValue (assignment B rows selected rank)) =
      (neighbors B rows i).card :=
  count_finRange _ _ ((graph B rows).Adj i) (fun j => edgeLit_value B rows selected rank i j)

private theorem crossing_count (rows : Rows) (selected : Bool → Finset Vertex) (rank : Fin 7)
    (side : Bool) (i : Vertex) :
    ((List.finRange 14).map fun j => lit (.hit side i j)).countP (literalValue (assignment B rows selected rank)) =
      countCrossings B rows (selected side) i := by
  rw [count_finRange _ _ (fun j => j ∈ selected side ∧ (graph B rows).Adj i j)]
  · congr 1
    ext j
    simp [neighbors]
  · intro j
    rw [Bool.eq_iff_iff]
    simp [value, edgeBit, and_comm]

private theorem above_step (rows : Rows) (i : Fin 4) (j : Outside) :
    (decide (∀ k : Outside, j.val ≤ k.val → (k ∈ rows i.castSucc ↔ k ∈ rows i.succ))) =
      ((decide (j ∈ rows i.castSucc) == decide (j ∈ rows i.succ)) &&
        decide (∀ k : Outside, j.val + 1 ≤ k.val → (k ∈ rows i.castSucc ↔ k ∈ rows i.succ))) := by
  rw [Bool.eq_iff_iff]
  simp only [Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq, decide_eq_decide]
  constructor
  · intro h
    exact ⟨h j le_rfl, fun k hk => h k (by omega)⟩
  · rintro ⟨hBit, hMore⟩ k hk
    by_cases hkj : k = j
    · subst k
      exact hBit
    · have hVal : k.val ≠ j.val := fun h => hkj (Fin.ext h)
      exact hMore k (by omega)

private theorem gates_interpreted (rows : Rows) (selected : Bool → Finset Vertex) (rank : Fin 7) :
    ∀ g ∈ gates B, g.interpreted (assignment B rows selected rank) := by
  intro g hg
  simp only [gates, each, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hg
  rcases hg with rfl | ⟨i, _, k, _, rfl⟩ | ⟨side, _, i, _, h⟩ | ⟨i, _, h⟩
  · simp [RootCoverageGate.interpreted, RootCoverageGate.output, RootCoverageGate.value, value]
  · simp only [RootCoverageGate.interpreted, RootCoverageGate.output, RootCoverageGate.value, value_lit,
      beq_true, value, edge_count]
  · rcases h with ⟨j, _, rfl⟩ | ⟨k, _, rfl | rfl | rfl⟩
    · simp [RootCoverageGate.interpreted, RootCoverageGate.output, RootCoverageGate.value, value, edgeLit_value]
    · simp only [RootCoverageGate.interpreted, RootCoverageGate.output, RootCoverageGate.value, value_lit,
        beq_true, value, crossing_count]
    · simp [RootCoverageGate.interpreted, RootCoverageGate.output, RootCoverageGate.value, value]
    · have hlt : countCrossings B rows (selected side) i < k.val + 1 ↔
          ¬ k.val + 1 ≤ countCrossings B rows (selected side) i := Nat.not_le.symm
      simp only [RootCoverageGate.interpreted, RootCoverageGate.output, RootCoverageGate.value,
        value_lit, value, beq_true, beq_false, List.all_cons, List.all_nil, Bool.and_true, hlt, decide_not]
  · rcases h with rfl | ⟨j, _, rfl | rfl⟩
    · simp only [RootCoverageGate.interpreted, RootCoverageGate.output, RootCoverageGate.value,
        value_lit, beq_true, value, decide_eq_true_eq]
      intro j hj
      have hlt := j.isLt
      omega
    · simp [RootCoverageGate.interpreted, RootCoverageGate.output, RootCoverageGate.value, value]
    · simpa [RootCoverageGate.interpreted, RootCoverageGate.output, RootCoverageGate.value, value] using
        above_step rows i j

private theorem mapped_edge_bound (i : Vertex) (l : Literal Nat)
    (h : l ∈ (List.finRange 14).map (edgeLit B i)) : l.1 ≤ base := by
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
  exact edgeLit_le_base B i j

private theorem gates_primary : ∀ g ∈ gates B, g.primary base := by
  intro g hg
  simp only [gates, each, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hg
  rcases hg with rfl | ⟨i, _, k, _, rfl⟩ | ⟨side, _, i, _, h⟩ | ⟨i, _, h⟩
  · exact ⟨number_le_base _, by simp [RootCoverageGate.inputs]⟩
  · exact ⟨number_le_base _, mapped_edge_bound B i⟩
  · rcases h with ⟨j, _, rfl⟩ | ⟨k, _, rfl | rfl | rfl⟩
    · refine ⟨number_le_base _, fun l hl => ?_⟩
      simp only [RootCoverageGate.inputs, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl
      · exact edgeLit_le_base B i j
      · exact number_le_base _
    · refine ⟨number_le_base _, fun l hl => ?_⟩
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp hl
      exact number_le_base _
    · refine ⟨number_le_base _, fun l hl => ?_⟩
      simp only [RootCoverageGate.inputs, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact number_le_base _
    · refine ⟨number_le_base _, fun l hl => ?_⟩
      simp only [RootCoverageGate.inputs, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact number_le_base _
  · rcases h with rfl | ⟨j, _, rfl | rfl⟩
    · exact ⟨number_le_base _, by simp [RootCoverageGate.inputs]⟩
    · refine ⟨number_le_base _, fun l hl => ?_⟩
      simp only [RootCoverageGate.inputs, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact number_le_base _
    · refine ⟨number_le_base _, fun l hl => ?_⟩
      simp only [RootCoverageGate.inputs, List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact number_le_base _

private theorem count_each {n : Nat} (f : Fin n → List α) (p : α → Bool) :
    (each n f).countP p = ∑ i, (f i).countP p := by
  simp only [each, List.countP_flatMap, ← List.sum_toFinset _ (List.nodup_finRange _),
    List.toFinset_finRange, Function.comp_apply]

private theorem count_two (f : α → Bool) (a b : α) :
    [a, b].countP f = [f a, f b].countP id := rfl

private theorem degree_deficit_count (h : Nat) :
    [decide (3 ≤ h), decide (4 ≤ h)].countP id = spokeDeficit h := by
  have h3 : 3 ≤ h ↔ ¬ h < 3 := Nat.not_lt.symm
  have h4 : 4 ≤ h ↔ ¬ h < 4 := Nat.not_lt.symm
  by_cases hsmall : h < 3 <;> by_cases hmid : h < 4 <;>
    (simp [spokeDeficit, h3, h4, hsmall, hmid]; try omega)

private theorem cost_count (rows : Rows) (selected : Bool → Finset Vertex) (rank : Fin 7) (side : Bool) :
    (costLits side).countP (literalValue (assignment B rows selected rank)) =
      cost B rows side (selected side) := by
  let S := selected side
  let allowed := fun i : Vertex => side = false ∨ i ≠ 13
  let d := fun i : Vertex => spokeDeficit (neighbors B rows i).card
  let s := fun i : Vertex => 2 - countCrossings B rows S i
  have hAllowed (i : Vertex) : (side && i == (13 : Vertex)) = false ↔ allowed i := by
    cases side <;> by_cases h : i = (13 : Vertex) <;> simp [allowed, h]
  unfold costLits
  rw [count_each]
  calc
    _ = ∑ i, ((if i ∈ S then d i else 0) + (if i ∉ S ∧ allowed i then s i else 0)) := by
      apply sum_congr rfl
      intro i _
      rw [List.countP_append]
      congr 1
      · rw [count_two]
        by_cases hi : i ∈ S
        · simpa [value, S, d, hi] using degree_deficit_count (neighbors B rows i).card
        · simp [value, S, hi]
      · cases h : side && i == (13 : Vertex) with
        | false =>
          have ha := (hAllowed i).mp h
          by_cases hi : i ∈ S
          · simp [value, S, hi]
          · simp only [Bool.false_eq_true, if_false]
            rw [count_two]
            simpa [value, S, hi, ha, s] using coverage_shortage_count (countCrossings B rows S i)
        | true =>
          have ha : ¬ allowed i := fun h' => by simpa [h] using ((hAllowed i).mpr h')
          simp [ha]
    _ = _ := by
      rw [sum_add_distrib]
      change _ = (∑ i ∈ S, d i) + ∑ i ∈ (univ \ S).filter allowed, s i
      congr 1
      · rw [← sum_filter]
        simp
      · rw [← sum_filter]
        apply sum_congr _ fun _ _ => rfl
        ext i
        simp [allowed]

private theorem map_lit_bound {xs : List α} {code : α → Primary} {sign : α → Bool}
    {l : Literal Nat} (h : l ∈ xs.map fun i => lit (code i) (sign i)) : l.1 ≤ base := by
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
  exact number_le_base _

private theorem vertex_bound (side : Bool) (l : Literal Nat) (h : l ∈ vertexLits side) : l.1 ≤ base :=
  map_lit_bound h

private theorem cost_bound (side : Bool) (l : Literal Nat) (h : l ∈ costLits side) : l.1 ≤ base := by
  obtain ⟨i, _, h⟩ := List.mem_flatMap.mp h
  by_cases hi : (side && i == (13 : Vertex)) = true
  · simp only [if_pos hi, List.append_nil, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> exact number_le_base _
  · simp only [if_neg hi, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;> exact number_le_base _

private theorem exactCount_primary {input : List (Literal Nat)} {n : Nat} {guard : Literal Nat}
    (hInput : ∀ l ∈ input, l.1 ≤ base) (hGuard : guard.1 ≤ base)
    {r : SequentialRequest} (hr : r ∈ coverageExactCount input n guard) : r.primary base := by
  simp only [coverageExactCount, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact ⟨hInput, by simpa⟩
  · refine ⟨fun l hl => ?_, by simpa⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact hInput i hi

private theorem requests_primary : ∀ r ∈ requests B, r.primary base := by
  intro req h
  simp only [requests, each, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc] at h
  rcases h with h | rfl | rfl | rfl | ⟨r, _, h⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact ⟨mapped_edge_bound B i, by simp⟩
  · exact ⟨vertex_bound false, by simp⟩
  · refine ⟨fun l hl => ?_, by simp⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hl
    exact vertex_bound false i hi
  · exact ⟨cost_bound false, by simp⟩
  · rcases h with h | h | rfl
    · exact exactCount_primary (fun _ h => map_lit_bound h) (number_le_base _) h
    · exact exactCount_primary (fun _ h => map_lit_bound h) (number_le_base _) h
    · refine ⟨cost_bound true, ?_⟩
      intro g hg
      cases Option.some.inj hg
      exact number_le_base _

private theorem requests_valid {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hw : Witnesses B rows selected rank) : ∀ r ∈ requests B, r.valid (assignment B rows selected rank) := by
  let a := assignment B rows selected rank
  have hChosen (r : Fin 7) (hr : literalValue a (lit (.rank r)) = true) : r = rank := by
    simpa [a, value] using hr
  have hOld : (oldLits true).countP (literalValue a) = oldCount (selected true) :=
    count_finRange _ _ _ (by intro i; simp [a, value])
  have hOutside : (outsideLits true).countP (literalValue a) = outsideCount (selected true) :=
    count_finRange _ _ _ (by intro i; simp [a, value])
  intro req h
  simp only [requests, each, List.mem_append, List.mem_flatMap, List.mem_cons, List.not_mem_nil,
    or_false, or_assoc] at h
  rcases h with h | rfl | rfl | rfl | ⟨r, _, h⟩
  · obtain ⟨i, _, rfl⟩ := List.mem_map.mp h
    exact ⟨by simp, fun _ => (Nat.le_of_eq (edge_count B rows selected rank i)).trans (hw.degree i)⟩
  · exact ⟨by simp, fun _ => (Nat.le_of_eq (vertex_count B rows selected rank false)).trans hw.globalUpper⟩
  · constructor
    · simp
    · intro _
      have hCount := coverage_count_add_neg a (vertexLits false)
      have hWidth : (vertexLits false).length = 14 := by simp [vertexLits]
      have hSelect : (vertexLits false).countP (literalValue a) = (selected false).card :=
        vertex_count B rows selected rank false
      have hLower := hw.globalLower
      change ((vertexLits false).map coverageNeg).countP (literalValue a) ≤ 8
      rw [hSelect, hWidth] at hCount
      omega
  · exact ⟨by simp, fun _ => (Nat.le_of_eq (cost_count B rows selected rank false)).trans hw.globalCost⟩
  · rcases h with h | h | rfl
    · exact coverageExactCount_valid (fun hr => (hChosen r hr).symm ▸ hOld.trans hw.rootOld) h
    · exact coverageExactCount_valid (fun hr => (hChosen r hr).symm ▸ hOutside.trans hw.rootOutside) h
    · constructor
      · intro guard hguard hg
        cases Option.some.inj hguard
        exact (Nat.le_of_eq (cost_count B rows selected rank true)).trans ((hChosen r hg).symm ▸ hw.rootCost)
      · simp

private theorem independence_primary (side : Bool) {c : CNF.Clause Nat}
    (hc : c ∈ independenceClauses B side) (l : Literal Nat) (hl : l ∈ c) : l.1 ≤ base := by
  simp only [independenceClauses, each, List.mem_flatMap, List.mem_singleton] at hc
  obtain ⟨i, _, j, _, rfl⟩ := hc
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl <;> first | exact number_le_base _ | exact edgeLit_le_base B i j

private theorem plain_primary (patterns : List (Old → Nat)) :
    ∀ c ∈ plainClauses B patterns, ∀ l ∈ c, l.1 ≤ base := by
  intro c hc l hl
  simp only [plainClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hc
  rcases hc with hc | hc | hc | hc | rfl | rfl | hc
  · simp only [rowClauses, each, List.mem_flatMap] at hc
    obtain ⟨i, _, j, _, k, _, hc⟩ := hc
    by_cases ha : outsideEdge B j k = true
    · simp [ha] at hc
      subst c
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;> exact number_le_base _
    · simp [ha] at hc
  · exact independence_primary B false hc l hl
  · exact independence_primary B true hc l hl
  · simp only [sortingClauses, each, List.mem_flatMap, List.mem_singleton] at hc
    obtain ⟨i, _, j, _, rfl⟩ := hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl <;> exact number_le_base _
  · rw [List.mem_singleton.mp hl]
    exact number_le_base _
  · exact map_lit_bound hl
  · obtain ⟨pattern, _, rfl⟩ := List.mem_map.mp hc
    obtain ⟨input, hInput, rfl⟩ := List.mem_map.mp hl
    obtain ⟨i, _, hInput⟩ := List.mem_flatMap.mp hInput
    change input.1 ≤ base
    exact map_lit_bound hInput

private theorem rootMaskCode_lt (row : Finset Outside) : rootMaskCode row < 2 ^ 8 := by
  simpa [rootMaskCode] using (BitVec.ofBoolListLE (List.ofFn fun j : Outside => decide (j ∈ row))).isLt

private theorem rank_independence_clause {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hw : Witnesses B rows selected rank) (side : Bool) {c : CNF.Clause Nat} (hc : c ∈ independenceClauses B side) :
    c.eval (assignment B rows selected rank) = true := by
  simp only [independenceClauses, each, List.mem_flatMap, List.mem_singleton] at hc
  obtain ⟨i, _, j, _, rfl⟩ := hc
  by_cases hi : i ∈ selected side
  · by_cases hj : j ∈ selected side
    · exact coverage_clause_sat_of_true (lit := coverageNeg (edgeLit B i j)) (by simp)
        (by simp [edgeLit_value, edgeBit, hw.independent side i hi j hj])
    · exact coverage_clause_sat_of_true (lit := lit (.chosen side j) false) (by simp) (by simp [value, hj])
  · exact coverage_clause_sat_of_true (lit := lit (.chosen side i) false) (by simp) (by simp [value, hi])

private theorem sorting_clause {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hw : Witnesses B rows selected rank) {c : CNF.Clause Nat} (hc : c ∈ sortingClauses) :
    c.eval (assignment B rows selected rank) = true := by
  simp only [sortingClauses, each, List.mem_flatMap, List.mem_singleton] at hc
  obtain ⟨i, _, j, _, rfl⟩ := hc
  refine coverage_lex_step_sat (a := assignment B rows selected rank)
    (sameAbove := lit (.sameAbove i j.succ))
    (left := lit (.edge i.castSucc j)) (right := lit (.edge i.succ j))
    (x := rootMaskCode (rows i.castSucc)) (y := rootMaskCode (rows i.succ))
    (k := j.val) (hw.sorted Fin.castSucc_lt_succ.le) ?_ ?_ ?_
  · simp [value]
  · simp [value]
  · intro hAbove k hk
    by_cases hEight : k < 8
    · let l : Outside := ⟨k, hEight⟩
      have hv : ∀ t : Outside, j.val + 1 ≤ t.val → (t ∈ rows i.castSucc ↔ t ∈ rows i.succ) := by
        simpa [value] using hAbove
      have hBit := hv l (by exact hk)
      change (rootMaskCode (rows i.castSucc)).testBit l.val = (rootMaskCode (rows i.succ)).testBit l.val
      simpa only [rootMaskCode_testBit, decide_eq_decide] using hBit
    · rw [Nat.testBit_eq_false_of_lt, Nat.testBit_eq_false_of_lt] <;>
        exact (rootMaskCode_lt _).trans_le (Nat.pow_le_pow_right (by decide) (by omega))

/-- The absence of a representative guarantees a differing bit for each
individually approved blocker image. -/
private theorem blocker_mismatch (catalogue : Catalogue) {rows : Rows}
    (hApproved : Catalogue.approved B catalogue = true)
    (b : Blocker catalogue.count) (hb : b ∈ catalogue.blockers)
    (hAbsent : ∀ r, ¬ Nonempty (graph B (catalogue.representatives r) ≃g graph B rows)) :
    ∃ i j, ¬ (j ∈ rows i ↔ j ∈ (Blocker.rows catalogue.representatives b) i) := by
  classical
  by_contra! hAll
  have hEqual : rows = Blocker.rows catalogue.representatives b :=
    funext fun i => Finset.ext fun j => hAll i j
  apply hAbsent b.representative
  rw [hEqual]
  exact Blocker.represents B catalogue.representatives b (List.all_eq_true.mp hApproved b hb)

private theorem plain_sat (catalogue : Catalogue) {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hApproved : Catalogue.approved B catalogue = true) (hw : Witnesses B rows selected rank)
    (hAbsent : ∀ r, ¬ Nonempty (graph B (catalogue.representatives r) ≃g graph B rows)) :
    ∀ c ∈ plainClauses B catalogue.patterns, c.eval (assignment B rows selected rank) = true := by
  intro c hc
  simp only [plainClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, or_assoc] at hc
  rcases hc with hc | hc | hc | hc | rfl | rfl | hc
  · simp only [rowClauses, each, List.mem_flatMap] at hc
    obtain ⟨i, _, j, _, k, _, hc⟩ := hc
    by_cases ha : outsideEdge B j k = true
    · simp [ha] at hc
      subst c
      by_cases hj : j ∈ rows i
      · have hk : k ∉ rows i := fun h => hw.independentRows i j hj k h (of_decide_eq_true ha)
        exact coverage_clause_sat_of_true (lit := lit (.edge i k) false) (by simp) (by simp [value, hk])
      · exact coverage_clause_sat_of_true (lit := lit (.edge i j) false) (by simp) (by simp [value, hj])
    · simp [ha] at hc
  · exact rank_independence_clause B hw false hc
  · exact rank_independence_clause B hw true hc
  · exact sorting_clause B hw hc
  · exact coverage_clause_sat_of_true (lit := lit (.chosen true 13) false) (by simp) (by simp [value, hw.rootOmitted])
  · exact coverage_clause_sat_of_true (lit := lit (.rank rank)) (by simp) (by simp [value])
  · obtain ⟨pattern, hp, rfl⟩ := List.mem_map.mp hc
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hp
    obtain ⟨i, j, hBit⟩ := blocker_mismatch B catalogue hApproved b hb hAbsent
    apply coverage_pattern_blocker_sat
    refine ⟨lit (.edge i j) ((rootMaskCode (Blocker.rows catalogue.representatives b i)).testBit j.val), ?_, ?_⟩
    · exact List.mem_flatMap.mpr ⟨i, List.mem_finRange i, List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩⟩
    · rw [Bool.eq_false_iff]
      simpa [value] using hBit

/-- If the input geometry belongs to none of the represented orbits,
its two support witnesses extend to an assignment of the exact compiled CNF. -/
theorem catalogueFormula_sat_of_not_represented (catalogue : Catalogue)
    {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hApproved : Catalogue.approved B catalogue = true) (hw : Witnesses B rows selected rank)
    (hAbsent : ∀ r, ¬ Nonempty (graph B (catalogue.representatives r) ≃g graph B rows)) :
    ∃ a : Nat → Bool, (catalogueFormula B catalogue).Sat a := by
  let patterns := catalogue.patterns
  have hPlain : ∀ c ∈ plainClauses B patterns, c.eval (assignment B rows selected rank) = true :=
    plain_sat B catalogue hApproved hw hAbsent
  obtain ⟨a, _, ha⟩ := rootCoverageFormula_sat (gates B) (plainClauses B patterns) (requests B) base
    (assignment B rows selected rank) (gates_interpreted B rows selected rank) (gates_primary B)
    hPlain (plain_primary B patterns) (requests_valid B hw) (requests_primary B)
  exact ⟨a, ha⟩

/-- A refutation of the exact Lean formula suffices for coverage by the
supplied representatives. The blocker checker is required only locally. -/
theorem represented_of_catalogueFormula_unsat (catalogue : Catalogue)
    {rows : Rows} {selected : Bool → Finset Vertex} {rank : Fin 7}
    (hApproved : Catalogue.approved B catalogue = true) (hw : Witnesses B rows selected rank)
    (hUnsat : (catalogueFormula B catalogue).Unsat) :
    ∃ r, Nonempty (graph B (catalogue.representatives r) ≃g graph B rows) := by
  classical
  by_contra hAbsent
  obtain ⟨a, ha⟩ := catalogueFormula_sat_of_not_represented B catalogue hApproved hw
    (fun r hr => hAbsent ⟨r, hr⟩)
  exact Bool.noConfusion (ha.symm.trans (hUnsat a))

end Topology

end Erdos151.Order67.RootCoverageCircuit
