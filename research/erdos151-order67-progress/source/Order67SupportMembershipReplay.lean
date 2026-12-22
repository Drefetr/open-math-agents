import Order67TypedMembershipReplay
import Mathlib.Data.Nat.Bitwise
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Fintype.Basic

/-! Five-bit membership columns for actual support families. -/

namespace Erdos151.Order67

def fiveMembershipMask (bits : Fin 5 → Bool) : Fin 32 :=
  ⟨(BitVec.ofBoolListLE (List.ofFn bits)).toNat, by
    simpa only [List.length_ofFn] using (BitVec.ofBoolListLE (List.ofFn bits)).isLt⟩

def fiveMaskHit (mask : Fin 32) (row : Fin 5) : Bool := mask.val.testBit row.val

@[simp] theorem fiveMaskHit_membership (bits : Fin 5 → Bool) (row : Fin 5) :
    fiveMaskHit (fiveMembershipMask bits) row = bits row := by
  have h : row.val < (List.ofFn bits).length := by simp
  change (BitVec.ofBoolListLE (List.ofFn bits)).getLsbD row.val = bits row
  rw [BitVec.getLsbD_ofBoolListLE, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]
  change (List.ofFn bits)[row.val]'h = bits row
  rw [List.getElem_ofFn]

def supportMembershipMask {V : Type*} [DecidableEq V]
    (supports : Fin 5 → Finset V) (v : V) : Fin 32 :=
  fiveMembershipMask fun i => decide (v ∈ supports i)

@[simp] theorem fiveMaskHit_support {V : Type*} [DecidableEq V]
    (supports : Fin 5 → Finset V) (v : V) (i : Fin 5) :
    fiveMaskHit (supportMembershipMask supports v) i = decide (v ∈ supports i) :=
  fiveMaskHit_membership _ _

theorem supportMembershipMask_eq_zero_iff {V : Type*} [DecidableEq V]
    (supports : Fin 5 → Finset V) (v : V) :
    supportMembershipMask supports v = 0 ↔ ∀ i, v ∉ supports i := by
  constructor
  · intro h i
    have hi := fiveMaskHit_support supports v i
    simpa [h, fiveMaskHit] using hi.symm
  · intro h
    apply Fin.ext
    apply Nat.zero_of_testBit_eq_false
    intro i
    by_cases hi : i < 5
    · change fiveMaskHit (supportMembershipMask supports v) ⟨i, hi⟩ = false
      exact (fiveMaskHit_support supports v ⟨i, hi⟩).trans (decide_eq_false (h ⟨i, hi⟩))
    · apply Nat.testBit_lt_two_pow
      have hm := (supportMembershipMask supports v).isLt
      have hp : 2^5 ≤ 2^i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt hi)
      exact hm.trans_le hp

abbrev FiveRowPair := {ij : Fin 5 × Fin 5 // ij.1 < ij.2}

def fivePairSpends {K : Type*} (good : K → Bool) (k : K) (mask : Fin 32)
    (ij : FiveRowPair) : Bool :=
  good k && (fiveMaskHit mask ij.val.1 && fiveMaskHit mask ij.val.2)

def selectedSupportVertices {V : Type*} [DecidableEq V]
    (supports : Fin 5 → Finset V) (vertices : List V) : List V :=
  vertices.filter fun v => decide (supportMembershipMask supports v ≠ 0)

private def verticesOfKind {V K : Type*} [DecidableEq K]
    (label : V → K) (vertices : List V) (k : K) : List V :=
  vertices.filter fun v => decide (label v = k)

private theorem grouped_vertices_perm {V K : Type*} [DecidableEq K]
    (label : V → K) {vertices : List V} {kinds : List K}
    (unique : kinds.Nodup) (covered : ∀ v ∈ vertices, label v ∈ kinds) :
    (kinds.flatMap (verticesOfKind label vertices)).Perm vertices := by
  induction kinds generalizing vertices with
  | nil =>
      cases vertices with
      | nil => exact .nil
      | cons v rest => exact (List.not_mem_nil (covered v (by simp))).elim
  | cons k ks ih =>
      obtain ⟨hk, hks⟩ := List.nodup_cons.mp unique
      let p : V → Bool := fun v => decide (label v = k)
      let rest := vertices.filter fun v => !p v
      have restCovered (v : V) (hv : v ∈ rest) : label v ∈ ks := by
        obtain ⟨hv, hne⟩ := List.mem_filter.mp hv
        rcases List.mem_cons.mp (covered v hv) with he | ht
        · simp [p, he] at hne
        · exact ht
      have sameGroups : ks.flatMap (verticesOfKind label rest) =
          ks.flatMap (verticesOfKind label vertices) := by
        apply List.flatMap_congr
        intro q hq
        have hn : q ≠ k := fun h => hk (h ▸ hq)
        simp only [verticesOfKind, rest, List.filter_filter]
        apply List.filter_congr
        intro v _
        by_cases he : label v = q <;> simp [p, he, hn]
      have htail := ih hks restCovered
      rw [sameGroups] at htail
      exact (htail.append_left (vertices.filter p)).trans (List.filter_append_perm p vertices)

def actualMembershipColumns {V K : Type*} [DecidableEq V] [DecidableEq K]
    (supports : Fin 5 → Finset V) (label : V → K) (vertices : List V) (k : K) : List (Fin 32) :=
  (verticesOfKind label (selectedSupportVertices supports vertices) k).map
    (supportMembershipMask supports)

def actualRowQuota {V K : Type*} [DecidableEq V] [DecidableEq K]
    (supports : Fin 5 → Finset V) (label : V → K) (vertices : List V) (k : K) (i : Fin 5) : ℕ :=
  columnCount (fun v => decide (label v = k ∧ v ∈ supports i)) vertices

def actualPairCount {V K : Type*} [DecidableEq V]
    (supports : Fin 5 → Finset V) (label : V → K) (good : K → Bool) (vertices : List V)
    (ij : FiveRowPair) : ℕ :=
  columnCount (fun v => good (label v) && (decide (v ∈ supports ij.val.1) &&
    decide (v ∈ supports ij.val.2))) vertices

private theorem actualMembershipRows {V K : Type*} [DecidableEq V] [DecidableEq K]
    (supports : Fin 5 → Finset V) (label : V → K) (vertices : List V) (k : K) (i : Fin 5) :
    columnCount (fun m => fiveMaskHit m i) (actualMembershipColumns supports label vertices k) =
      actualRowQuota supports label vertices k i := by
  simp only [actualMembershipColumns, actualRowQuota, columnCount, verticesOfKind,
    selectedSupportVertices, List.filter_map, List.length_map, List.filter_filter,
    Function.comp_apply, fiveMaskHit_support]
  congr 1
  apply List.filter_congr
  intro v _
  by_cases hv : v ∈ supports i
  · have hz : supportMembershipMask supports v ≠ 0 :=
      fun h => (supportMembershipMask_eq_zero_iff supports v).mp h i hv
    simp [hv, hz]
  · simp [hv]

private theorem typed_slots_actual {V K : Type*} [DecidableEq V] [DecidableEq K]
    (supports : Fin 5 → Finset V) (label : V → K) (vertices : List V) (kinds : List K)
    (grouped : (kinds.flatMap (verticesOfKind label (selectedSupportVertices supports vertices))).Perm
      (selectedSupportVertices supports vertices)) :
    typedColumnSlots (actualMembershipColumns supports label vertices) kinds =
      (selectedSupportVertices supports vertices).length := by
  rw [← grouped.length_eq, List.length_flatMap]
  simp [typedColumnSlots, actualMembershipColumns]

private theorem sum_columnCount_eq_flatMap {V K : Type*} (p : V → Bool) (cols : K → List V)
    (kinds : List K) : (kinds.map (fun k => columnCount p (cols k))).sum =
      columnCount p (kinds.flatMap cols) := by
  induction kinds with
  | nil => rfl
  | cons k ks ih =>
      rw [List.map_cons, List.sum_cons, ih, List.flatMap_cons]
      simp [columnCount, List.filter_append]

private theorem typed_spending_actual {V K : Type*} [DecidableEq V] [DecidableEq K]
    (supports : Fin 5 → Finset V) (label : V → K) (good : K → Bool)
    (vertices : List V) (kinds : List K) (ij : FiveRowPair)
    (grouped : (kinds.flatMap (verticesOfKind label (selectedSupportVertices supports vertices))).Perm
      (selectedSupportVertices supports vertices)) :
    typedColumnSpending (fivePairSpends good) (actualMembershipColumns supports label vertices)
      kinds ij = actualPairCount supports label good vertices ij := by
  let used := selectedSupportVertices supports vertices
  let group := verticesOfKind label used
  let p : V → Bool := fun v => good (label v) && (decide (v ∈ supports ij.val.1) &&
      decide (v ∈ supports ij.val.2))
  have spending (k : K) :
      columnCount (fun m => fivePairSpends good k m ij)
        (actualMembershipColumns supports label vertices k) = columnCount p (group k) := by
    simp only [actualMembershipColumns, columnCount, List.filter_map, List.length_map, fivePairSpends]
    congr 1
    apply List.filter_congr
    intro v hv
    have hlabel : label v = k := of_decide_eq_true (List.mem_filter.mp hv).2
    simp [p, hlabel]
  have keep : columnCount p used = columnCount p vertices := by
    simp only [used, selectedSupportVertices, columnCount, List.filter_filter]
    congr 1
    apply List.filter_congr
    intro v _
    by_cases hv : v ∈ supports ij.val.1
    · have hz : supportMembershipMask supports v ≠ 0 :=
        fun h => (supportMembershipMask_eq_zero_iff supports v).mp h ij.val.1 hv
      simp [hz]
    · simp [p, hv]
  calc
    _ = (kinds.map (fun k => columnCount p (group k))).sum := by
      simp only [typedColumnSpending, spending]
    _ = columnCount p (kinds.flatMap group) := sum_columnCount_eq_flatMap p group kinds
    _ = columnCount p used := (grouped.filter p).length_eq
    _ = _ := keep

private theorem flatten_column_perm {C : Type*} [LinearOrder C] {out inputs : List (List C)}
    (h : List.Forall₂ (fun a b => a.Perm b ∧ a.Pairwise (· ≤ ·)) out inputs) :
    out.flatten.Perm inputs.flatten := by
  induction h with
  | nil => exact .nil
  | cons hh _ ih => exact hh.1.append ih

private theorem pad_actual_columns {V K : Type*} [DecidableEq V] [DecidableEq K]
    (supports : Fin 5 → Finset V) (label : V → K) (vertices : List V) (kinds : List K)
    (grouped : (kinds.flatMap (verticesOfKind label (selectedSupportVertices supports vertices))).Perm
      (selectedSupportVertices supports vertices)) {out : List (List (Fin 32))}
    (columns : List.Forall₂ (fun a b => a.Perm b ∧ a.Pairwise (· ≤ ·)) out
      (kinds.map (actualMembershipColumns supports label vertices))) :
    (out.flatten ++ List.replicate (vertices.length -
      (selectedSupportVertices supports vertices).length) 0).Perm
      (vertices.map (supportMembershipMask supports)) := by
  let mask := supportMembershipMask supports
  let p : V → Bool := fun v => decide (mask v ≠ 0)
  let used := vertices.filter p
  let passive := vertices.filter fun v => !p v
  have partition : (used ++ passive).Perm vertices := List.filter_append_perm p vertices
  have hcount : vertices.length - used.length = passive.length := by
    have h := partition.length_eq
    rw [List.length_append] at h
    omega
  have hpassive : passive.map mask = List.replicate passive.length 0 := by
    rw [← List.length_map (f := mask) (as := passive)]
    apply List.eq_replicate_of_mem
    intro m hm
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have hvzero := (List.mem_filter.mp hv).2
    simpa [p] using hvzero
  have order : out.flatten.Perm (used.map mask) := by
    have hflat := flatten_column_perm columns
    rw [← List.flatMap_def] at hflat
    have hg := grouped.map mask
    rw [List.map_flatMap] at hg
    exact hflat.trans hg
  change (out.flatten ++ List.replicate (vertices.length - used.length) 0).Perm
    (vertices.map mask)
  rw [hcount, ← hpassive]
  exact (order.append_right (passive.map mask)).trans (by simpa only [List.map_append] using partition.map mask)

/-- Concrete supports enter the typed search with their actual row quotas and
pair counts. The sorted used masks and zero padding preserve every occurrence. -/
theorem exists_support_membership_replay {V K : Type*} [DecidableEq V] [DecidableEq K]
    (supports : Fin 5 → Finset V) (label : V → K) (good : K → Bool)
    (vertices : List V) (kinds : List K) (cap : FiveRowPair → ℕ)
    (unique : kinds.Nodup)
    (covered : ∀ v ∈ selectedSupportVertices supports vertices, label v ∈ kinds)
    (within : ∀ ij, actualPairCount supports label good vertices ij ≤ cap ij) :
    ∃ out : List (List (Fin 32)),
      List.Forall₂ (fun a b => a.Perm b ∧ a.Pairwise (· ≤ ·)) out
        (kinds.map (actualMembershipColumns supports label vertices)) ∧
      TypedColumnReplay (fun _ mask => mask ≠ 0) fiveMaskHit (fivePairSpends good) 1
        (actualRowQuota supports label vertices) kinds vertices.length cap out
        (vertices.length - (selectedSupportVertices supports vertices).length)
        (fun ij => cap ij - actualPairCount supports label good vertices ij) ∧
      (out.flatten ++ List.replicate (vertices.length -
        (selectedSupportVertices supports vertices).length) 0).Perm
        (vertices.map (supportMembershipMask supports)) := by
  have grouped := grouped_vertices_perm label unique covered
  have slots := typed_slots_actual supports label vertices kinds grouped
  have spending := typed_spending_actual supports label good vertices kinds
  have hlegal (k : K) (_ : k ∈ kinds) (m : Fin 32)
      (hm : m ∈ actualMembershipColumns supports label vertices k) :
      m ≠ 0 ∧ (1 : Fin 32) ≤ m ∧ ∃ i, fiveMaskHit m i = true := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hm
    have hvUsed := (List.mem_filter.mp hv).1
    have nonzero : supportMembershipMask supports v ≠ 0 :=
      of_decide_eq_true (List.mem_filter.mp hvUsed).2
    have atLeastOne : (1 : Fin 32) ≤ supportMembershipMask supports v := by
      change 1 ≤ (supportMembershipMask supports v).val
      have hval : (supportMembershipMask supports v).val ≠ 0 :=
        fun hv => nonzero (Fin.ext hv)
      omega
    obtain ⟨i, hi⟩ : ∃ i, v ∈ supports i := by
      by_contra hn
      exact nonzero ((supportMembershipMask_eq_zero_iff supports v).mpr
        (fun i hi => hn ⟨i, hi⟩))
    exact ⟨nonzero, atLeastOne, i, by simp [hi]⟩
  have hfits : typedColumnSlots (actualMembershipColumns supports label vertices) kinds ≤
      vertices.length := by
    rw [slots]
    apply List.length_filter_le
  have hpairs (ij : FiveRowPair) :
      typedColumnSpending (fivePairSpends good) (actualMembershipColumns supports label vertices)
        kinds ij ≤ cap ij := (spending ij grouped).le.trans (within ij)
  obtain ⟨out, hcols, htrace⟩ := exists_typed_column_replay hlegal
    (fun k _ => actualMembershipRows supports label vertices k) hfits hpairs
  exact ⟨out, hcols, by simpa only [slots, spending _ grouped] using htrace,
    pad_actual_columns supports label vertices kinds grouped hcols⟩

end Erdos151.Order67
