import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! Simultaneous elimination of impossible terminal rows and low masks. -/

namespace Erdos151.Order67

open Finset

variable {Source Row Mask Requirement : Type*}
variable [Fintype Source] [DecidableEq Source] [DecidableEq Requirement]

/-- The current domains for rows at each source and for masks that can
occur as the bare high contacts of a physical low. -/
structure RowMaskDomains (Source Row Mask : Type*) where
  rows : Source → Finset Row
  masks : Finset Mask

/-- Refine the mask universe against every source, then require each
remaining row to have witnesses for all its requests and global requests. -/
def pruneRowMasks
    (allows : Source → Row → Mask → Bool) (witnesses : Requirement → Mask → Bool)
    (globalRequirements : Finset Requirement) (rowRequirements : Source → Row → Finset Requirement)
    (state : RowMaskDomains Source Row Mask) : RowMaskDomains Source Row Mask :=
  let masks := state.masks.filter fun m => ∀ i, ∃ r ∈ state.rows i, allows i r m = true
  ⟨fun i => (state.rows i).filter fun r => ∀ q ∈ globalRequirements ∪ rowRequirements i r,
    ∃ m ∈ masks, allows i r m = true ∧ witnesses q m = true, masks⟩

/-- Check that each other source still has some compatible row. The two
rows must give simultaneous mask witnesses for their requests. -/
def pruneRowMaskPairs
    (allows : Source → Row → Mask → Bool) (witnesses : Requirement → Mask → Bool)
    (compatible : Source → Row → Source → Row → Bool)
    (globalRequirements : Finset Requirement) (rowRequirements : Source → Row → Finset Requirement)
    (state : RowMaskDomains Source Row Mask) : RowMaskDomains Source Row Mask :=
  ⟨fun i => (state.rows i).filter fun r =>
      ∀ j ∈ univ.erase i, ∃ s ∈ state.rows j, compatible i r j s = true ∧
        ∀ q ∈ globalRequirements ∪ rowRequirements i r ∪ rowRequirements j s,
          ∃ m ∈ state.masks,
            allows i r m = true ∧ allows j s m = true ∧ witnesses q m = true,
    state.masks⟩

/-- A physical family supplies a row at each source, admits every physical
mask at every such row, and realizes each required witness. -/
structure PhysicalRowMasks
    (allows : Source → Row → Mask → Bool) (witnesses : Requirement → Mask → Bool)
    (globalRequirements : Finset Requirement) (rowRequirements : Source → Row → Finset Requirement)
    (actual : Source → Row) (present : Finset Mask) : Prop where
  allowed : ∀ i m, m ∈ present → allows i (actual i) m = true
  global_witness : ∀ q ∈ globalRequirements, ∃ m ∈ present, witnesses q m = true
  local_witness : ∀ i q, q ∈ rowRequirements i (actual i) → ∃ m ∈ present, witnesses q m = true

omit [DecidableEq Source] in
/-- One mask and row pass preserves an actual family and all its masks. -/
theorem physical_rows_survive_pruneRowMasks
    {allows : Source → Row → Mask → Bool} {witnesses : Requirement → Mask → Bool}
    {globalRequirements : Finset Requirement} {rowRequirements : Source → Row → Finset Requirement}
    {state : RowMaskDomains Source Row Mask} {actual : Source → Row} {present : Finset Mask}
    (hPhysical : PhysicalRowMasks allows witnesses globalRequirements rowRequirements actual present)
    (hRows : ∀ i, actual i ∈ state.rows i) (hMasks : present ⊆ state.masks) :
    let next := pruneRowMasks allows witnesses globalRequirements rowRequirements state
    (∀ i, actual i ∈ next.rows i) ∧ present ⊆ next.masks := by
  dsimp [pruneRowMasks]
  have hNextMasks : present ⊆ state.masks.filter
      (fun m => ∀ i, ∃ r ∈ state.rows i, allows i r m = true) := by
    intro m hm
    exact mem_filter.mpr ⟨hMasks hm, fun i => ⟨actual i, hRows i, hPhysical.allowed i m hm⟩⟩
  refine ⟨?_, hNextMasks⟩
  intro i
  apply mem_filter.mpr
  refine ⟨hRows i, ?_⟩
  intro q hq
  have hWitness := (mem_union.mp hq).elim (hPhysical.global_witness q) (hPhysical.local_witness i q)
  obtain ⟨m, hm, hq⟩ := hWitness
  exact ⟨m, hNextMasks hm, hPhysical.allowed i m hm, hq⟩

/-- An actual family also survives the additional pair tests. -/
theorem physical_rows_survive_pruneRowMaskPairs
    {allows : Source → Row → Mask → Bool} {witnesses : Requirement → Mask → Bool}
    {compatible : Source → Row → Source → Row → Bool}
    {globalRequirements : Finset Requirement} {rowRequirements : Source → Row → Finset Requirement}
    {state : RowMaskDomains Source Row Mask} {actual : Source → Row} {present : Finset Mask}
    (hPhysical : PhysicalRowMasks allows witnesses globalRequirements rowRequirements actual present)
    (hCompatible : ∀ i j, i ≠ j → compatible i (actual i) j (actual j) = true)
    (hRows : ∀ i, actual i ∈ state.rows i) (hMasks : present ⊆ state.masks) :
    ∀ i, actual i ∈ (pruneRowMaskPairs allows witnesses compatible globalRequirements rowRequirements state).rows i := by
  intro i
  apply mem_filter.mpr
  refine ⟨hRows i, ?_⟩
  intro j hj
  refine ⟨actual j, hRows j, hCompatible i j (mem_erase.mp hj).1.symm, ?_⟩
  intro q hq
  have hWitness := (mem_union.mp hq).elim
    (fun h => (mem_union.mp h).elim (hPhysical.global_witness q) (hPhysical.local_witness i q))
    (hPhysical.local_witness j q)
  obtain ⟨m, hm, hq⟩ := hWitness
  exact ⟨m, hMasks hm, hPhysical.allowed i m hm, hPhysical.allowed j m hm, hq⟩

/-- A finite replay can interleave single-row passes and pair passes. -/
def replayRowMaskPruning
    (allows : Source → Row → Mask → Bool) (witnesses : Requirement → Mask → Bool)
    (compatible : Source → Row → Source → Row → Bool)
    (globalRequirements : Finset Requirement) (rowRequirements : Source → Row → Finset Requirement) :
    List Bool → RowMaskDomains Source Row Mask → RowMaskDomains Source Row Mask
  | [], state => state
  | pairPass :: rest, state =>
    let next := if pairPass then pruneRowMaskPairs allows witnesses compatible globalRequirements rowRequirements state
      else pruneRowMasks allows witnesses globalRequirements rowRequirements state
    replayRowMaskPruning allows witnesses compatible globalRequirements rowRequirements rest next

/-- Neither pass can delete a physical mask or the corresponding actual
row family, independently of how often the replay uses each pass. -/
theorem physical_rows_survive_replayRowMaskPruning
    {allows : Source → Row → Mask → Bool} {witnesses : Requirement → Mask → Bool}
    {compatible : Source → Row → Source → Row → Bool}
    {globalRequirements : Finset Requirement} {rowRequirements : Source → Row → Finset Requirement}
    {actual : Source → Row} {present : Finset Mask}
    (hPhysical : PhysicalRowMasks allows witnesses globalRequirements rowRequirements actual present)
    (hCompatible : ∀ i j, i ≠ j → compatible i (actual i) j (actual j) = true)
    (passes : List Bool) (state : RowMaskDomains Source Row Mask)
    (hRows : ∀ i, actual i ∈ state.rows i) (hMasks : present ⊆ state.masks) :
    let next := replayRowMaskPruning allows witnesses compatible globalRequirements rowRequirements passes state
    (∀ i, actual i ∈ next.rows i) ∧ present ⊆ next.masks := by
  induction passes generalizing state with
  | nil => exact ⟨hRows, hMasks⟩
  | cons pairPass rest ih =>
    cases pairPass with
    | false =>
      obtain ⟨hNextRows, hNextMasks⟩ := physical_rows_survive_pruneRowMasks hPhysical hRows hMasks
      exact ih _ hNextRows hNextMasks
    | true =>
      have hNextRows := physical_rows_survive_pruneRowMaskPairs hPhysical hCompatible hRows hMasks
      exact ih _ hNextRows hMasks

end Erdos151.Order67
