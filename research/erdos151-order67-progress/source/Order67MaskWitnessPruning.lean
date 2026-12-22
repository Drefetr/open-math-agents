import Order67HighRowProjection

/-! Soundness of finite mask witness pruning. The model is independent of the
particular incidence encoding: masks live in a finite universe, sources have
live rows, each row allows masks and carries local request pools, and there
are also global request pools. -/

namespace Erdos151.Order67

open Finset

universe u v w

variable {Source : Type u} {Row : Type v} {Mask : Type w}
variable [DecidableEq Source] [DecidableEq Row] [DecidableEq Mask]

/-- A finite mask/row projection on which witness pruning acts. -/
structure MaskProjection (Source : Type u) (Row : Type v) (Mask : Type w)
    [DecidableEq Source] [DecidableEq Row] [DecidableEq Mask] where
  sources : Finset Source
  maskUniverse : Finset Mask
  liveRows : Source → Finset Row
  allows : Row → Finset Mask
  globalRequests : Finset (Finset Mask)
  localRequests : Row → Finset (Finset Mask)

/-- Boolean test that an allowed mask from `U` meets each global and local
request for a row. Keeping this as a bounded Boolean computation makes the
pruning step executable. -/
def rowMeetsRequests (P : MaskProjection Source Row Mask)
    (U : Finset Mask) (r : Row) : Bool :=
  (P.globalRequests ∪ P.localRequests r).fold (· && ·) true fun Q =>
    U.fold (· || ·) false fun m => decide (m ∈ P.allows r) && decide (m ∈ Q)

/-- Boolean test that every source has some live row allowing a mask. -/
def maskHasSourceWitnesses (P : MaskProjection Source Row Mask) (m : Mask) : Bool :=
  P.sources.fold (· && ·) true fun s =>
    (P.liveRows s).fold (· || ·) false fun r => decide (m ∈ P.allows r)

private theorem foldBoolAnd_eq_true_iff {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Bool) :
    s.fold (· && ·) true p = true ↔ ∀ a ∈ s, p a = true := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.fold_insert, ha, ih]

private theorem foldBoolOr_eq_true_iff {α : Type*} [DecidableEq α]
    (s : Finset α) (p : α → Bool) :
    s.fold (· || ·) false p = true ↔ ∃ a ∈ s, p a = true := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => simp [Finset.fold_insert, ha, ih]

/-- One simultaneous witness-pruning round. A mask stays in the universe
only if every source has at least one live row that allows it. -/
def witnessPrune (P : MaskProjection Source Row Mask) : MaskProjection Source Row Mask := by
  let U' := P.maskUniverse.filter fun m =>
    maskHasSourceWitnesses P m = true
  exact { P with
    maskUniverse := U'
    liveRows := fun s => (P.liveRows s).filter (fun r => rowMeetsRequests P U' r = true) }

/-- A realization chooses a live row per source and an actual mask set. Each
chosen row allows every actual mask; all global and chosen-row local requests
meet the actual mask set. -/
def MaskRealizes (P : MaskProjection Source Row Mask)
    (actual : Finset Mask) (chosen : Source → Row) : Prop :=
  actual ⊆ P.maskUniverse ∧
  (∀ s ∈ P.sources, chosen s ∈ P.liveRows s) ∧
  (∀ s ∈ P.sources, actual ⊆ P.allows (chosen s)) ∧
  (∀ Q ∈ P.globalRequests, ∃ m ∈ actual, m ∈ Q) ∧
  (∀ s ∈ P.sources, ∀ Q ∈ P.localRequests (chosen s),
    ∃ m ∈ actual, m ∈ Q)

theorem mask_realizes_witnessPrune
    (P : MaskProjection Source Row Mask)
    {actual : Finset Mask} {chosen : Source → Row}
    (h : MaskRealizes P actual chosen) :
    MaskRealizes (witnessPrune P) actual chosen := by
  rcases h with ⟨hActual, hChosenLive, hAllowed, hGlobal, hLocal⟩
  have hActual' : actual ⊆ (witnessPrune P).maskUniverse := by
    intro m hm
    change m ∈ P.maskUniverse.filter (fun z => maskHasSourceWitnesses P z = true)
    rw [mem_filter]
    refine ⟨hActual hm, ?_⟩
    unfold maskHasSourceWitnesses
    rw [foldBoolAnd_eq_true_iff]
    intro s hs
    rw [foldBoolOr_eq_true_iff]
    exact ⟨chosen s, hChosenLive s hs, by simp [hAllowed s hs hm]⟩
  have hGood (s : Source) (hs : s ∈ P.sources) :
      rowMeetsRequests P (witnessPrune P).maskUniverse (chosen s) = true := by
    unfold rowMeetsRequests
    rw [foldBoolAnd_eq_true_iff]
    intro Q hQ
    rw [foldBoolOr_eq_true_iff]
    rcases mem_union.mp hQ with hQGlobal | hQLocal
    · obtain ⟨m, hmA, hmQ⟩ := hGlobal Q hQGlobal
      exact ⟨m, hActual' hmA, by simp [hAllowed s hs hmA, hmQ]⟩
    · obtain ⟨m, hmA, hmQ⟩ := hLocal s hs Q hQLocal
      exact ⟨m, hActual' hmA, by simp [hAllowed s hs hmA, hmQ]⟩
  refine ⟨hActual', ?_, hAllowed, hGlobal, hLocal⟩
  · intro s hs
    change chosen s ∈ (P.liveRows s).filter (fun r => rowMeetsRequests P
      (P.maskUniverse.filter fun m => maskHasSourceWitnesses P m = true) r = true)
    rw [mem_filter]
    exact ⟨hChosenLive s hs, by simpa [witnessPrune] using hGood s hs⟩

/-- Iterating the simultaneous pruning round preserves every realization. -/
def witnessPruneIter : Nat →
    MaskProjection Source Row Mask →
    MaskProjection Source Row Mask
  | 0, P => P
  | n + 1, P => witnessPruneIter n (witnessPrune P)

theorem mask_realizes_witnessPruneIter
    (n : Nat) (P : MaskProjection Source Row Mask)
    {actual : Finset Mask} {chosen : Source → Row}
    (h : MaskRealizes P actual chosen) :
    MaskRealizes (witnessPruneIter n P) actual chosen := by
  induction n generalizing P with
  | zero => simpa [witnessPruneIter] using h
  | succ n ih =>
      simpa [witnessPruneIter] using
        ih (P := witnessPrune P) (mask_realizes_witnessPrune P h)

/-- An empty global request pool in the current universe rules out a
realization. -/
theorem no_mask_realization_of_empty_global_pool
    (P : MaskProjection Source Row Mask)
    (Q : Finset Mask) (hQ : Q ∈ P.globalRequests)
    (hEmpty : ∀ m ∈ P.maskUniverse, m ∉ Q) :
    ∀ actual chosen, ¬ MaskRealizes P actual chosen := by
  intro actual chosen hReal
  rcases hReal with ⟨hActual, _, _, hGlobal, _⟩
  obtain ⟨m, hmA, hmQ⟩ := hGlobal Q hQ
  exact hEmpty m (hActual hmA) hmQ

/-- An empty live-row domain at a source rules out a realization. -/
theorem no_mask_realization_of_empty_source_rows
    (P : MaskProjection Source Row Mask)
    (s : Source) (hs : s ∈ P.sources)
    (hEmpty : P.liveRows s = ∅) :
    ∀ actual chosen, ¬ MaskRealizes P actual chosen := by
  intro actual chosen hReal
  rcases hReal with ⟨_, hChosen, _, _, _⟩
  have hc := hChosen s hs
  rw [hEmpty] at hc
  simpa using hc

/-- Consequently, witness pruning cannot report an empty required pool or
an empty source row when a realization exists. -/
theorem witnessPrune_nonempty_obstructions
    (P : MaskProjection Source Row Mask)
    {actual : Finset Mask} {chosen : Source → Row}
    (h : MaskRealizes P actual chosen) :
    (∀ Q ∈ P.globalRequests,
      ∃ m ∈ (witnessPrune P).maskUniverse, m ∈ Q) ∧
    (∀ s ∈ P.sources, (witnessPrune P).liveRows s ≠ ∅) := by
  have hp := mask_realizes_witnessPrune P h
  rcases hp with ⟨_, hChosen, _, hGlobal, _⟩
  constructor
  · intro Q hQ
    obtain ⟨m, hmA, hmQ⟩ := hGlobal Q hQ
    exact ⟨m, (mask_realizes_witnessPrune P h).1 hmA, hmQ⟩
  · intro s hs hEmpty
    have hmem := hChosen s hs
    rw [hEmpty] at hmem
    simpa using hmem

end Erdos151.Order67
