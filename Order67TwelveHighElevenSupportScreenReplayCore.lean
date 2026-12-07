import Order67TwelveHighElevenSupportScreenDataCore
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.Sublists

/-! Packed support checks and sound monotone forcing for marked vertices. -/
namespace Erdos151.Order67.TwelveHighEleven.SupportScreen

open Finset SimpleGraph
open scoped BigOperators

abbrev Vertex := Fin 5 ⊕ Fin 7

abbrev label : Vertex ≃ Fin 12 := finSumFinEquiv

def vertexRow (rows : Array Nat) (i : Fin 12) : Nat := rows[i.val]?.getD 0

private def maskCount (m : Nat) : Nat := (maskFinset (n := 12) m).card

@[simp] private theorem maskCount_code (S : Finset (Fin 12)) :
    maskCount (rootMaskCode S) = S.card := by simp [maskCount]

private theorem and_code (S T : Finset (Fin 12)) :
    maskFinset (rootMaskCode S &&& rootMaskCode T) = S ∩ T := by
  ext i
  simp [Nat.testBit_and, Bool.and_eq_true]

private def available (r : Array Nat) (p x : Fin 12) : Bool :=
  decide (x ≠ p) && !((vertexRow r p).testBit x.val) &&
    decide (vertexRow r x &&& vertexRow r p = 0)

private def baseIndependent (r : Array Nat) (p : Fin 12) : Bool :=
  (List.finRange 12).all fun x =>
    !((vertexRow r p).testBit x.val) || decide (vertexRow r x &&& vertexRow r p = 0)

private def supportMask (r : Array Nat) (p x y : Fin 12) : Nat :=
  (vertexRow r p ||| 2 ^ y.val) ||| 2 ^ x.val

private def score (r : Array Nat) (p : Fin 12) (support : Nat) : Nat :=
  ∑ w ∈ (univ \ insert p (maskFinset support)), min 2 (maskCount (vertexRow r w &&& support))

def canSupport (r : Array Nat) (p : Fin 12) (marked : Nat) : Bool :=
  baseIndependent r p &&
    (List.finRange 12).any fun x =>
      available r p x &&
      (List.finRange 12).any fun y =>
        decide (x < y) && available r p y && !((vertexRow r x).testBit y.val) &&
        decide (11 + maskCount (supportMask r p x y &&& marked) ≤ score r p (supportMask r p x y))

def degreeFourMarks (r : Array Nat) : Finset (Fin 12) :=
  univ.filter fun p => maskCount (vertexRow r p) = 4

def forcedMarks (r : Array Nat) : Finset (Fin 12) :=
  univ.filter fun p => p ∈ degreeFourMarks r ∨
    (maskCount (vertexRow r p) = 3 ∧ canSupport r p (rootMaskCode (degreeFourMarks r)) = false)

def supportsColumns (r : Array Nat) (marked : Finset (Fin 12)) : Bool :=
  (List.finRange 5).all fun x =>
    let p := label (.inl x)
    decide (maskCount (vertexRow r p) ≠ 3) || canSupport r p (rootMaskCode marked)

def rejects (r : Array Nat) : Bool :=
  !((List.finRange 12).all (fun p => decide (maskCount (vertexRow r p) ≤ 4))) ||
    !(supportsColumns r (degreeFourMarks r) && supportsColumns r (forcedMarks r))

def cappedOutside {V : Type*} [Fintype V] [DecidableEq V] (B : SimpleGraph V) [DecidableRel B.Adj]
    (p : V) (Y : Finset V) : Nat :=
  ∑ w ∈ (univ \ insert p Y), min 2 ((Y.filter (B.Adj w)).card)

open Classical in
private theorem canSupport_of_replacement {r : Array Nat} {B : SimpleGraph (Fin 12)}
    [DecidableRel B.Adj]
    (hRows : ∀ p, vertexRow r p = rootMaskCode (B.neighborFinset p))
    {p : Fin 12} {Y F : Finset (Fin 12)}
    (hDeg : B.degree p = 3) (hYInd : B.IsIndepSet Y) (hY5 : Y.card = 5)
    (hPY : p ∉ Y) (hBase : B.neighborFinset p ⊆ Y)
    (hScore : 11 + (Y ∩ F).card ≤ cappedOutside B p Y) :
    canSupport r p (rootMaskCode F) = true := by
  let N := B.neighborFinset p
  have hN3 : N.card = 3 := (B.card_neighborFinset_eq_degree p).trans hDeg
  have hPair : (Y \ N).card = 2 := by rw [card_sdiff_of_subset hBase, hY5, hN3]
  obtain ⟨x, y, hxy, hPairEq⟩ := card_eq_two.mp hPair
  have hx : x ∈ Y \ N := by rw [hPairEq]; exact mem_insert_self _ _
  have hy : y ∈ Y \ N := by rw [hPairEq]; exact mem_insert_of_mem (mem_singleton_self _)
  have hOrder (a b : Fin 12) (ha : a ∈ Y \ N) (hb : b ∈ Y \ N) (hab : a ≠ b)
      (hEq : Y \ N = {a,b}) (hLt : a < b) : canSupport r p (rootMaskCode F) = true := by
    have hDis (v : Fin 12) (hv : v ∈ Y) : Disjoint (B.neighborFinset v) N := by
      apply Finset.disjoint_left.mpr
      intro w hvw hw
      have hEdge := (B.mem_neighborFinset v w).1 hvw
      exact hYInd hv (hBase hw) hEdge.ne hEdge
    have hZero (v : Fin 12) (hv : v ∈ Y) : vertexRow r v &&& vertexRow r p = 0 := by
      simp only [hRows]
      apply rootMaskCode_and_eq_zero
      simpa only [maskFinset_rootMaskCode] using hDis v hv
    have hAvail (v : Fin 12) (hv : v ∈ Y \ N) : available r p v = true := by
      obtain ⟨hvY, hvN⟩ := mem_sdiff.mp hv
      have hvp : v ≠ p := fun h => hPY (h ▸ hvY)
      have hBit : (vertexRow r p).testBit v.val = false := by
        rw [hRows, rootMaskCode_testBit]
        exact decide_eq_false hvN
      simp [available, hvp, hBit, hZero v hvY]
    have hBaseInd : baseIndependent r p = true := by
      unfold baseIndependent
      apply List.all_eq_true.mpr
      intro v _
      by_cases hv : v ∈ N
      · simp [hZero v (hBase hv)]
      · have hBit : (vertexRow r p).testBit v.val = false := by
          rw [hRows, rootMaskCode_testBit]
          exact decide_eq_false hv
        simp [hBit]
    have hYEq : Y = insert a (insert b N) := by
      ext v
      simp only [mem_insert]
      constructor
      · intro hv
        by_cases hvN : v ∈ N
        · exact Or.inr (Or.inr hvN)
        · have hMem : v ∈ Y \ N := mem_sdiff.mpr ⟨hv, hvN⟩
          rw [hEq] at hMem
          rcases mem_insert.mp hMem with h | h
          · exact Or.inl h
          · exact Or.inr (Or.inl (mem_singleton.mp h))
      · rintro (rfl | rfl | hv)
        · exact (mem_sdiff.mp ha).1
        · exact (mem_sdiff.mp hb).1
        · exact hBase hv
    have hSupport : supportMask r p a b = rootMaskCode Y := by
      rw [supportMask, hRows, rootMaskCode_insert, rootMaskCode_insert, ← hYEq]
    have hAB : (vertexRow r a).testBit b.val = false := by
      rw [hRows, rootMaskCode_testBit]
      apply decide_eq_false
      intro hAdj
      exact hYInd (mem_sdiff.mp ha).1 (mem_sdiff.mp hb).1 hab ((B.mem_neighborFinset a b).1 hAdj)
    have hPackedScore : score r p (rootMaskCode Y) = cappedOutside B p Y := by
      unfold score cappedOutside
      rw [maskFinset_rootMaskCode]
      apply sum_congr rfl
      intro v _
      rw [hRows]
      unfold maskCount
      rw [and_code]
      have hEq : B.neighborFinset v ∩ Y = Y.filter (B.Adj v) := by
        ext w
        simp [and_comm]
      rw [hEq]
    have hPackedBudget : 11 + maskCount (rootMaskCode Y &&& rootMaskCode F) ≤
        score r p (rootMaskCode Y) := by
      rw [hPackedScore]
      unfold maskCount
      rw [and_code]
      exact hScore
    unfold canSupport
    rw [hBaseInd, Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨a, List.mem_finRange _, ?_⟩
    rw [hAvail a ha, Bool.true_and]
    apply List.any_eq_true.mpr
    refine ⟨b, List.mem_finRange _, ?_⟩
    simp [hLt, hAvail b hb, hAB, hSupport, hPackedBudget]
  rcases lt_or_gt_of_ne hxy with hlt | hgt
  · exact hOrder x y hx hy hxy hPairEq hlt
  · exact hOrder y x hy hx hxy.symm (by rw [hPairEq, pair_comm]) hgt

open Classical in
/-- One forcing round preserves membership in every admissible marking. -/
theorem rejects_eq_false_of_replacements {r : Array Nat} {B : SimpleGraph (Fin 12)}
    [DecidableRel B.Adj] (marks : Finset (Fin 12))
    (hRows : ∀ p, vertexRow r p = rootMaskCode (B.neighborFinset p))
    (hDegree : ∀ p, B.degree p ≤ 4)
    (hMarkX : ∀ x : Fin 5, label (.inl x) ∉ marks)
    (hMark4 : ∀ p, B.degree p = 4 → p ∈ marks)
    (hSupport : ∀ p ∉ marks, B.degree p = 3 →
      ∃ Y : Finset (Fin 12), B.IsIndepSet Y ∧ Y.card = 5 ∧ p ∉ Y ∧ B.neighborFinset p ⊆ Y ∧
        11 + (Y ∩ marks).card ≤ cappedOutside B p Y) :
    rejects r = false := by
  have hDeg (p : Fin 12) : maskCount (vertexRow r p) = B.degree p := by
    simp [hRows, B.card_neighborFinset_eq_degree]
  have hForced0 : degreeFourMarks r ⊆ marks := by
    intro p hp
    exact hMark4 p ((hDeg p).symm.trans (mem_filter.mp hp).2)
  have hWitness (F : Finset (Fin 12)) (hF : F ⊆ marks) (p : Fin 12)
      (hp : p ∉ marks) (h3 : B.degree p = 3) : canSupport r p (rootMaskCode F) = true := by
    obtain ⟨Y, hInd, h5, hOut, hBase, hScore⟩ := hSupport p hp h3
    have hSub : Y ∩ F ⊆ Y ∩ marks := inter_subset_inter (Subset.refl Y) hF
    exact canSupport_of_replacement hRows h3 hInd h5 hOut hBase
      ((Nat.add_le_add_left (card_le_card hSub) 11).trans hScore)
  have hForced1 : forcedMarks r ⊆ marks := by
    intro p hp
    rcases (mem_filter.mp hp).2 with hF | ⟨h3, hFail⟩
    · exact hForced0 hF
    · by_contra hNot
      exact Bool.false_ne_true (hFail.symm.trans
        (hWitness _ hForced0 p hNot ((hDeg p).symm.trans h3)))
  have hPass (F : Finset (Fin 12)) (hF : F ⊆ marks) : supportsColumns r F = true := by
    unfold supportsColumns
    apply List.all_eq_true.mpr
    intro x _
    by_cases h3 : B.degree (label (.inl x)) = 3
    · simp [hDeg, h3, hWitness F hF _ (hMarkX x) h3]
    · simp [hDeg, h3]
  have hAllDeg : (List.finRange 12).all (fun p => decide (maskCount (vertexRow r p) ≤ 4)) = true := by
    apply List.all_eq_true.mpr
    intro p _
    exact decide_eq_true ((hDeg p).trans_le (hDegree p))
  simp [rejects, hAllDeg, hPass _ hForced0, hPass _ hForced1]

abbrev TailEdge := Fin 7 × Fin 7

def crossSet (shape : Nat) (x : Fin 7) : Finset (Fin 5) :=
  univ.filter fun i => crossBit shape i.val x.val = true

def tailOptions (shape : Nat) : List TailEdge :=
  (List.finRange 7).flatMap fun x =>
    ((List.finRange 7).filter fun y => decide (x < y) &&
      decide (Disjoint (crossSet shape x) (crossSet shape y))).map (fun y => ⟨x, y⟩)

def cutAdj (shape : Nat) (edges : List TailEdge) : Vertex → Vertex → Bool
  | .inl _, .inl _ => false
  | .inl i, .inr w | .inr w, .inl i => crossBit shape i.val w.val
  | .inr i, .inr j => edges.contains (i,j) || edges.contains (j,i)

def packedRows (shape : Nat) (edges : List TailEdge) : Array Nat :=
  Array.ofFn fun p : Fin 12 =>
    rootMaskCode (univ.filter fun q => cutAdj shape edges (label.symm p) (label.symm q) = true)

theorem vertexRow_packedRows (shape : Nat) (edges : List TailEdge) (p : Fin 12) :
    vertexRow (packedRows shape edges) p = rootMaskCode
      (univ.filter fun q => cutAdj shape edges (label.symm p) (label.symm q) = true) := by
  simp [vertexRow, packedRows, p.isLt]

def checkCompletionChunk (shape : Fin 12) (chunk : Fin 16) : Bool :=
  let allowed := tailOptions shape.val
  let front := (((allowed.take 4).sublists)[chunk.val]?).getD []
  (allowed.drop 4).sublists.all fun back => rejects (packedRows shape.val (front ++ back))

theorem all_completions_rejected_of_checks
    (hChecks : ∀ r j, checkCompletionChunk r j = true)
    {shape : Nat} (hShape : shape < canonicalRows.length)
    {edges : List TailEdge} (hEdges : edges.Sublist (tailOptions shape)) :
    rejects (packedRows shape edges) = true := by
  have hBound : shape < 12 := by simpa [canonicalRows] using hShape
  let allowed := tailOptions shape
  have hSplit : edges.Sublist (allowed.take 4 ++ allowed.drop 4) := by
    rw [List.take_append_drop]
    exact hEdges
  obtain ⟨front, back, rfl, hFront, hBack⟩ := List.sublist_append_iff.mp hSplit
  obtain ⟨j, hj, hGet⟩ := List.mem_iff_getElem.mp (List.mem_sublists.mpr hFront)
  have hj16 : j < 16 := by
    have hTake : (allowed.take 4).length ≤ 4 := by simp
    have hPow := Nat.pow_le_pow_right (by decide : 0 < 2) hTake
    rw [List.length_sublists] at hj
    omega
  have hCheck := hChecks ⟨shape, hBound⟩ ⟨j, hj16⟩
  change (allowed.drop 4).sublists.all (fun back =>
    rejects (packedRows shape (((allowed.take 4).sublists[j]?).getD [] ++ back))) = true at hCheck
  rw [List.getElem?_eq_getElem hj, hGet] at hCheck
  exact List.all_eq_true.mp hCheck back (List.mem_sublists.mpr hBack)

#print axioms rejects_eq_false_of_replacements

end Erdos151.Order67.TwelveHighEleven.SupportScreen
