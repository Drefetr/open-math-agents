import Order67TwelveHighElevenSupportScreenReplayCore

/-! From a twelve-vertex high cut to the kernel-checked support screen. -/
namespace Erdos151.Order67.TwelveHighEleven.SupportScreen

open Finset SimpleGraph
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

private def pull (f : Fin 12 ≃ V) (S : Finset V) : Finset (Fin 12) :=
  univ.filter fun v => f v ∈ S

@[simp] private theorem mem_pull (f : Fin 12 ≃ V) (S : Finset V) (v : Fin 12) :
    v ∈ pull f S ↔ f v ∈ S := by simp [pull]

private theorem pull_map (f : Fin 12 ≃ V) (S : Finset V) : (pull f S).map f.toEmbedding = S := by
  ext v
  constructor
  · intro h
    obtain ⟨w, hw, rfl⟩ := mem_map.mp h
    exact (mem_pull f S w).1 hw
  · intro h
    obtain ⟨w, rfl⟩ := f.surjective v
    exact mem_map.mpr ⟨w, (mem_pull f S w).2 h, rfl⟩

private theorem pull_card (f : Fin 12 ≃ V) (S : Finset V) : (pull f S).card = S.card := by
  calc
    _ = ((pull f S).map f.toEmbedding).card := (card_map _).symm
    _ = S.card := congrArg card (pull_map f S)

open Classical in
private theorem pull_neighbor (B : SimpleGraph V) [DecidableRel B.Adj]
    (f : Fin 12 ≃ V) (p : Fin 12) :
    (B.comap f).neighborFinset p = pull f (B.neighborFinset (f p)) := by
  ext v
  rw [(B.comap f).mem_neighborFinset, mem_pull, B.mem_neighborFinset] <;> rfl

open Classical in
private theorem pull_cappedOutside (B : SimpleGraph V) [DecidableRel B.Adj]
    (f : Fin 12 ≃ V) (p : Fin 12) (Y : Finset V) :
    cappedOutside (B.comap f) p (pull f Y) = cappedOutside B (f p) Y := by
  have hOutside : (univ \ insert p (pull f Y)) = pull f (univ \ insert (f p) Y) := by
    ext v
    simp
  unfold cappedOutside
  rw [hOutside]
  calc
    _ = ∑ v ∈ (pull f (univ \ insert (f p) Y)).map f.toEmbedding,
        min 2 ((Y.filter (B.Adj v)).card) := by
      rw [sum_map]
      apply sum_congr rfl
      intro v _
      have hNear : (pull f Y).filter ((B.comap f).Adj v) = pull f (Y.filter (B.Adj (f v))) := by
        ext w
        simp only [mem_filter, mem_pull] <;> rfl
      rw [hNear, pull_card] <;> rfl
    _ = _ := by rw [pull_map]

open Classical in
/-- Abstract high-support contradiction for a labeled independent five-set
and its seven-vertex complement. The possible degree-two column is label zero. -/
theorem support_screen_impossible_of_checked_columns
    (hChunks : ∀ small r, checkCrossingChunk small r = true)
    (hGraphs : ∀ r j, checkCompletionChunk r j = true)
    (B : SimpleGraph V) [DecidableRel B.Adj] (e : Vertex ≃ V) (marks : Finset V)
    (small : Bool)
    (hIndX : ∀ i j : Fin 5, ¬ B.Adj (e (.inl i)) (e (.inl j)))
    (hCol : ∀ i : Fin 5, (univ.filter fun w : Fin 7 => B.Adj (e (.inl i)) (e (.inr w))).card =
      modeCounts small i)
    (hRow : ∀ w : Fin 7, let S := univ.filter fun i : Fin 5 => B.Adj (e (.inl i)) (e (.inr w))
      2 ≤ S.card ∧ S.card ≤ 3)
    (hTail : ∀ w z : Fin 7, B.Adj (e (.inr w)) (e (.inr z)) →
      ∀ i : Fin 5, ¬ (B.Adj (e (.inl i)) (e (.inr w)) ∧ B.Adj (e (.inl i)) (e (.inr z))))
    (hDegree : ∀ v, B.degree v ≤ 4)
    (hMarkX : ∀ i : Fin 5, e (.inl i) ∉ marks)
    (hMark4 : ∀ v, B.degree v = 4 → v ∈ marks)
    (hSupport : ∀ p ∉ marks, B.degree p = 3 →
      ∃ Y : Finset V, B.IsIndepSet Y ∧ Y.card = 5 ∧ p ∉ Y ∧ B.neighborFinset p ⊆ Y ∧
        11 + (Y ∩ marks).card ≤ cappedOutside B p Y) : False := by
  let raw : Fin 7 → Nat := fun w =>
    rootMaskCode (univ.filter fun i : Fin 5 => B.Adj (e (.inl i)) (e (.inr w)))
  let s := Tuple.sort raw
  let rows := raw ∘ s
  have hSorted : Monotone rows := Tuple.monotone_sort raw
  have hBound (w : Fin 7) : rows w < 32 := rootMaskCode_bound _
  have hRows (w : Fin 7) :
      2 ≤ (List.finRange 5).countP (fun i => (rows w).testBit i.val) ∧
        (List.finRange 5).countP (fun i => (rows w).testBit i.val) ≤ 3 := by
    simpa only [rows, Function.comp_apply, raw, rowMask_count] using hRow (s w)
  have hCols (i : Fin 5) :
      (univ.filter fun w => (rows w).testBit i.val = true).card = modeCounts small i := by
    rw [← hCol i]
    apply card_bij (fun w _ => s w)
    · intro w hw
      have hBit := (mem_filter.mp hw).2
      simpa [rows, raw] using hBit
    · intro w _ z _ hEq
      exact s.injective hEq
    · intro w hw
      refine ⟨s.symm w, ?_, s.apply_symm_apply w⟩
      simpa [rows, raw] using hw
  obtain ⟨shape, hShape, p, q, hBits⟩ :=
    crossing_shape_coverage_of_chunks hChunks rows small hSorted hBound hRows hCols
  let g : Vertex ≃ V := (Equiv.sumCongr p (q.trans s)).trans e
  have hGI (i : Fin 5) : g (.inl i) = e (.inl (p i)) := rfl
  have hGW (w : Fin 7) : g (.inr w) = e (.inr (s (q w))) := rfl
  have hCross (i : Fin 5) (w : Fin 7) :
      crossBit shape i.val w.val = true ↔ B.Adj (g (.inl i)) (g (.inr w)) := by
    rw [hBits i w, hGI, hGW]
    simp [rows, raw]
  let edges := (tailOptions shape).filter fun xy => decide (B.Adj (g (.inr xy.1)) (g (.inr xy.2)))
  have hSublist : edges.Sublist (tailOptions shape) := List.filter_sublist
  have hEdgeForward {x y : Fin 7} (h : (x,y) ∈ edges) : B.Adj (g (.inr x)) (g (.inr y)) :=
    of_decide_eq_true (List.mem_filter.mp h).2
  have hEdgeBack {x y : Fin 7} (hLt : x < y) (hAdj : B.Adj (g (.inr x)) (g (.inr y))) :
      (x,y) ∈ edges := by
    have hDis : Disjoint (crossSet shape x) (crossSet shape y) := by
      apply Finset.disjoint_left.mpr
      intro i hix hiy
      have hx := (hCross i x).1 (mem_filter.mp hix).2
      have hy := (hCross i y).1 (mem_filter.mp hiy).2
      rw [hGW, hGW] at hAdj
      rw [hGI, hGW] at hx hy
      exact hTail (s (q x)) (s (q y)) hAdj (p i) ⟨hx, hy⟩
    refine List.mem_filter.mpr ⟨?_, decide_eq_true hAdj⟩
    refine List.mem_flatMap.mpr ⟨x, List.mem_finRange _, ?_⟩
    exact List.mem_map.mpr ⟨y, List.mem_filter.mpr ⟨List.mem_finRange _, by simp [hLt, hDis]⟩, rfl⟩
  have hAdj : ∀ x y : Vertex, cutAdj shape edges x y = true ↔ B.Adj (g x) (g y) := by
    intro x y
    rcases x with i | i <;> rcases y with j | j
    · simp [cutAdj, hGI, hIndX]
    · exact hCross i j
    · exact (hCross j i).trans (B.adj_comm _ _)
    · simp only [cutAdj, Bool.or_eq_true, List.contains_iff_mem]
      constructor
      · rintro (h | h)
        · exact hEdgeForward h
        · exact (hEdgeForward h).symm
      · intro h
        have hne : i ≠ j := fun he => h.ne (congrArg (fun w => g (.inr w)) he)
        rcases lt_or_gt_of_ne hne with hLt | hGt
        · exact Or.inl (hEdgeBack hLt h)
        · exact Or.inr (hEdgeBack hGt h.symm)
  let f : Fin 12 ≃ V := label.symm.trans g
  let C := B.comap f
  let M := pull f marks
  have hDeg (v : Fin 12) : C.degree v = B.degree (f v) := by
    rw [← C.card_neighborFinset_eq_degree, pull_neighbor B f, pull_card, B.card_neighborFinset_eq_degree]
  have hMatch (v : Fin 12) : vertexRow (packedRows shape edges) v = rootMaskCode (C.neighborFinset v) := by
    rw [vertexRow_packedRows]
    apply congrArg rootMaskCode
    ext w
    rw [C.mem_neighborFinset]
    simp [hAdj, C, f, SimpleGraph.comap]
  have hPromise (v : Fin 12) (hNot : v ∉ M) (hv : C.degree v = 3) :
      ∃ Y : Finset (Fin 12), C.IsIndepSet Y ∧ Y.card = 5 ∧ v ∉ Y ∧ C.neighborFinset v ⊆ Y ∧
        11 + (Y ∩ M).card ≤ cappedOutside C v Y := by
    have hNotMark : f v ∉ marks := fun h => hNot ((mem_pull f marks v).2 h)
    obtain ⟨Y, hYInd, hY5, hVY, hNY, hScore⟩ := hSupport (f v) hNotMark ((hDeg v).symm.trans hv)
    let Y' := pull f Y
    have hY'Ind : C.IsIndepSet Y' := by
      intro a ha b hb hab hEdge
      exact hYInd ((mem_pull f Y a).1 ha) ((mem_pull f Y b).1 hb)
        (fun h => hab (f.injective h)) hEdge
    have hY'5 : Y'.card = 5 := (pull_card f Y).trans hY5
    have hVY' : v ∉ Y' := fun h => hVY ((mem_pull f Y v).1 h)
    have hNY' : C.neighborFinset v ⊆ Y' := by
      rw [show C.neighborFinset v = pull f (B.neighborFinset (f v)) from pull_neighbor B f v]
      exact fun x hx => (mem_pull f Y x).2 (hNY ((mem_pull f _ x).1 hx))
    have hCap : 11 + (Y' ∩ M).card ≤ cappedOutside C v Y' := by
      have hInt : Y' ∩ M = pull f (Y ∩ marks) := by ext x; simp [Y', M]
      rw [hInt, pull_card]
      change 11 + (Y ∩ marks).card ≤ cappedOutside (B.comap f) v (pull f Y)
      rw [pull_cappedOutside]
      exact hScore
    exact ⟨Y', hY'Ind, hY'5, hVY', hNY', hCap⟩
  have hPass := rejects_eq_false_of_replacements M hMatch
    (fun v => (hDeg v).trans_le (hDegree (f v)))
    (fun i => by simpa [M, f, hGI] using hMarkX (p i))
    (fun v hv => (mem_pull f marks v).2 (hMark4 (f v) ((hDeg v).symm.trans hv)))
    hPromise
  have hReject := all_completions_rejected_of_checks hGraphs hShape hSublist
  exact Bool.false_ne_true (hPass.symm.trans hReject)

open Classical in
/-- The support screen with no preassigned position for the possible degree-two column. -/
theorem support_screen_impossible_of_checks
    (hChunks : ∀ small r, checkCrossingChunk small r = true)
    (hGraphs : ∀ r j, checkCompletionChunk r j = true)
    (B : SimpleGraph V) [DecidableRel B.Adj] (e : Vertex ≃ V) (marks : Finset V)
    (hIndX : ∀ i j : Fin 5, ¬ B.Adj (e (.inl i)) (e (.inl j)))
    (hCol : let col := fun i : Fin 5 =>
        (univ.filter fun w : Fin 7 => B.Adj (e (.inl i)) (e (.inr w))).card
      (∀ i, col i = 2 ∨ col i = 3) ∧ (∀ i j, col i = 2 → col j = 2 → i = j))
    (hRow : ∀ w : Fin 7, let S := univ.filter fun i : Fin 5 => B.Adj (e (.inl i)) (e (.inr w))
      2 ≤ S.card ∧ S.card ≤ 3)
    (hTail : ∀ w z : Fin 7, B.Adj (e (.inr w)) (e (.inr z)) →
      ∀ i : Fin 5, ¬ (B.Adj (e (.inl i)) (e (.inr w)) ∧ B.Adj (e (.inl i)) (e (.inr z))))
    (hDegree : ∀ v, B.degree v ≤ 4)
    (hMarkX : ∀ i : Fin 5, e (.inl i) ∉ marks)
    (hMark4 : ∀ v, B.degree v = 4 → v ∈ marks)
    (hSupport : ∀ p ∉ marks, B.degree p = 3 →
      ∃ Y : Finset V, B.IsIndepSet Y ∧ Y.card = 5 ∧ p ∉ Y ∧ B.neighborFinset p ⊆ Y ∧
        11 + (Y ∩ marks).card ≤ cappedOutside B p Y) : False := by
  let col := fun i : Fin 5 => (univ.filter fun w : Fin 7 => B.Adj (e (.inl i)) (e (.inr w))).card
  change (∀ i, col i = 2 ∨ col i = 3) ∧ (∀ i j, col i = 2 → col j = 2 → i = j) at hCol
  by_cases hTwo : ∃ i, col i = 2
  · obtain ⟨i, hi⟩ := hTwo
    let p : Equiv.Perm (Fin 5) := Equiv.swap 0 i
    let e' := (Equiv.sumCongr p (Equiv.refl (Fin 7))).trans e
    have hEL (j : Fin 5) : e' (.inl j) = e (.inl (p j)) := rfl
    have hER (w : Fin 7) : e' (.inr w) = e (.inr w) := rfl
    have hZero : p 0 = i := by simp [p]
    have hMode (j : Fin 5) : col (p j) = modeCounts true j := by
      by_cases hEq : j = 0
      · subst j
        simpa [hZero, modeCounts] using hi
      · have hNe : col (p j) ≠ 2 := fun h =>
          hEq (p.injective ((hCol.2 _ _ h hi).trans hZero.symm))
        simpa [modeCounts, hEq] using (hCol.1 (p j)).resolve_left hNe
    have hRow' (w : Fin 7) :
        (univ.filter fun j : Fin 5 => B.Adj (e' (.inl j)) (e' (.inr w))).card =
          (univ.filter fun j : Fin 5 => B.Adj (e (.inl j)) (e (.inr w))).card := by
      apply card_bij (fun j _ => p j)
      · intro j hj
        simpa only [mem_filter, mem_univ, true_and, hEL, hER] using hj
      · intro j _ k _ h
        exact p.injective h
      · intro j hj
        refine ⟨p.symm j, ?_, p.apply_symm_apply j⟩
        simpa [hEL, hER] using hj
    exact support_screen_impossible_of_checked_columns hChunks hGraphs B e' marks true
      (fun j k => by simpa [hEL] using hIndX (p j) (p k))
      (fun j => by simpa [col, hEL, hER] using hMode j)
      (fun w => by dsimp only; rw [hRow']; exact hRow w)
      (fun w z h j => by
        rw [hER, hER] at h
        simpa [hEL, hER] using hTail w z h (p j))
      hDegree (fun j => by simpa [hEL] using hMarkX (p j)) hMark4 hSupport
  · exact support_screen_impossible_of_checked_columns hChunks hGraphs B e marks false hIndX
      (fun i => (hCol.1 i).resolve_left (fun h => hTwo ⟨i, h⟩))
      hRow hTail hDegree hMarkX hMark4 hSupport

#print axioms support_screen_impossible_of_checks

end Erdos151.Order67.TwelveHighEleven.SupportScreen
