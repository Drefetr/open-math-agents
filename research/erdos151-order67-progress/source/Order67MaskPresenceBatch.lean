import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Order67BarePacking
import Order67SequentialBatch

/-! Charging mask-presence flags to distinct physical lows. -/

namespace Erdos151.Order67

open Finset SimpleGraph Std.Sat
open scoped BigOperators

variable {Low Mask : Type*} [DecidableEq Mask]

/-- The high vertices joined by bare edges to a physical low. -/
noncomputable def bareHighMask {n : Nat} (G : SimpleGraph (Fin n))
    (H : Finset (Fin n)) (l : Fin n) : Finset (Fin n) := by
  classical
  exact H.filter (Bare G l)

@[simp] theorem mem_bareHighMask {n : Nat} {G : SimpleGraph (Fin n)}
    {H : Finset (Fin n)} {l v : Fin n} :
    v ∈ bareHighMask G H l ↔ v ∈ H ∧ Bare G l v := by
  classical
  simp [bareHighMask]

theorem bareHighMask_independent {n : Nat} {G : SimpleGraph (Fin n)}
    (H : Finset (Fin n)) (l : Fin n) : G.IsIndepSet (bareHighMask G H l) := by
  intro u hu v hv _ huv
  have huBare := (mem_bareHighMask.mp hu).2
  have hvBare := (mem_bareHighMask.mp hv).2
  exact huBare.2 ⟨v, hvBare.1.symm, huv.symm⟩

theorem bareHighMask_card_le_degree {n : Nat} {G : SimpleGraph (Fin n)}
    (H : Finset (Fin n)) (l : Fin n) : (bareHighMask G H l).card ≤ bareDegree G l := by
  classical
  apply card_le_card
  intro v hv
  exact mem_filter.mpr ⟨mem_univ v, (mem_bareHighMask.mp hv).2⟩

theorem bareContacts_high_eq_mask_inter_card {n : Nat} {G : SimpleGraph (Fin n)}
    {S H : Finset (Fin n)} (hS : S ⊆ H) (l : Fin n) :
    bareContacts G S l = (S ∩ bareHighMask G H l).card := by
  classical
  apply congrArg Finset.card
  ext v
  simp only [mem_filter, mem_inter, mem_bareHighMask]
  exact ⟨fun h => ⟨h.1, hS h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

/-- The exact count of lows whose masks contain a high is its bare spoke count. -/
theorem card_lows_with_mem_bareHighMask {n : Nat} {G : SimpleGraph (Fin n)}
    {H : Finset (Fin n)} {v : Fin n} (hv : v ∈ H) :
    ((univ \ H).filter fun l => v ∈ bareHighMask G H l).card =
      bareContacts G (univ \ H) v := by
  classical
  apply congrArg Finset.card
  ext l
  simp only [mem_filter, mem_bareHighMask, hv, true_and]
  have reverse {x y : Fin n} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm, fun ⟨z, hzy, hzx⟩ => h.2 ⟨z, hzx, hzy⟩⟩
  exact and_congr_right fun _ => ⟨reverse, reverse⟩

/-- Choose one physical low for each selected occurring mask. -/
noncomputable def maskRepresentative (lows : Finset Low) (mask : Low → Mask)
    (selected : Finset Mask) (m : ↥(selected ∩ lows.image mask)) : Low :=
  Classical.choose (Finset.mem_image.mp (Finset.mem_inter.mp m.property).2)

theorem maskRepresentative_spec (lows : Finset Low) (mask : Low → Mask)
    (selected : Finset Mask) (m : ↥(selected ∩ lows.image mask)) :
    maskRepresentative lows mask selected m ∈ lows ∧
      mask (maskRepresentative lows mask selected m) = m.val :=
  Classical.choose_spec (Finset.mem_image.mp (Finset.mem_inter.mp m.property).2)

theorem maskRepresentative_injective (lows : Finset Low) (mask : Low → Mask)
    (selected : Finset Mask) : Function.Injective (maskRepresentative lows mask selected) := by
  intro a b hab
  apply Subtype.ext
  calc
    a.val = mask (maskRepresentative lows mask selected a) :=
      (maskRepresentative_spec lows mask selected a).2.symm
    _ = mask (maskRepresentative lows mask selected b) := congrArg mask hab
    _ = b.val := (maskRepresentative_spec lows mask selected b).2

/-- Distinct present masks can charge their weights to distinct physical lows. -/
theorem maskPresence_weight_le_physical (lows : Finset Low) (mask : Low → Mask)
    (selected : Finset Mask) (weight : Mask → ℕ) (cost : Low → ℕ)
    (hCharge : ∀ v ∈ lows, mask v ∈ selected → weight (mask v) ≤ cost v) :
    (∑ m ∈ selected ∩ lows.image mask, weight m) ≤ ∑ v ∈ lows, cost v := by
  classical
  let present := selected ∩ lows.image mask
  let rep := maskRepresentative lows mask selected
  have hSub : present.attach.image rep ⊆ lows := by
    intro v hv
    obtain ⟨m, _, rfl⟩ := Finset.mem_image.mp hv
    exact (maskRepresentative_spec lows mask selected m).1
  calc
    (∑ m ∈ present, weight m) = ∑ m ∈ present.attach, weight m.val :=
      (Finset.sum_attach present weight).symm
    _ ≤ ∑ m ∈ present.attach, cost (rep m) := by
      apply Finset.sum_le_sum
      intro m _
      have hm := maskRepresentative_spec lows mask selected m
      rw [← hm.2]
      apply hCharge (rep m) hm.1
      rw [hm.2]
      exact (Finset.mem_inter.mp m.property).1
    _ = ∑ v ∈ present.attach.image rep, cost v :=
      (Finset.sum_image (fun _ _ _ _ h => maskRepresentative_injective lows mask selected h)).symm
    _ ≤ ∑ v ∈ lows, cost v :=
      sum_le_sum_of_subset_of_nonneg hSub (fun _ _ _ => Nat.zero_le _)

/-- Positional requests may repeat a mask; each occurrence pays a unit. -/
theorem countP_maskPresence_eq_weight (lows : Finset Low) (mask : Low → Mask)
    (input : List Mask) :
    input.countP (fun m => decide (m ∈ lows.image mask)) =
      ∑ m ∈ input.toFinset ∩ lows.image mask, input.count m := by
  let p : Mask → Bool := fun m => decide (m ∈ lows.image mask)
  let present := input.dedup.filter p
  have hNodup : present.Nodup := (List.nodup_dedup input).filter p
  have hSets : present.toFinset = input.toFinset ∩ lows.image mask := by
    ext m
    simp [present, p]
  calc
    input.countP p = (present.map (fun m => input.count m)).sum :=
      (List.sum_map_count_dedup_filter_eq_countP p input).symm
    _ = ∑ m ∈ present.toFinset, input.count m := (List.sum_toFinset _ hNodup).symm
    _ = _ := by rw [hSets]

theorem countP_maskPresence_le_physical (lows : Finset Low) (mask : Low → Mask)
    (input : List Mask) (cost : Low → ℕ)
    (hCharge : ∀ v ∈ lows, mask v ∈ input → input.count (mask v) ≤ cost v) :
    input.countP (fun m => decide (m ∈ lows.image mask)) ≤ ∑ v ∈ lows, cost v := by
  rw [countP_maskPresence_eq_weight]
  exact maskPresence_weight_le_physical lows mask input.toFinset
    (fun m => input.count m) cost (fun v hv hm => hCharge v hv (List.mem_toFinset.mp hm))

/-- Insert mask-presence flags into an assignment, leaving the other flags available for rows. -/
def maskPresenceAssignment (lows : Finset Low) (mask : Low → Mask)
    (catalogue : Finset Mask) (index : Mask → Nat) (rows : Nat → Bool) (v : Nat) : Bool :=
  if v ∈ catalogue.image index then
    decide (v ∈ (catalogue ∩ lows.image mask).image index)
  else rows v

theorem maskPresenceAssignment_at_mask (lows : Finset Low) (mask : Low → Mask)
    (catalogue : Finset Mask) (index : Mask → Nat) (rows : Nat → Bool)
    (hIndex : Set.InjOn index (catalogue : Set Mask))
    {m : Mask} (hm : m ∈ catalogue) :
    maskPresenceAssignment lows mask catalogue index rows (index m) =
      decide (m ∈ lows.image mask) := by
  have hAt : index m ∈ catalogue.image index := mem_image_of_mem index hm
  have hImage : index m ∈ (catalogue ∩ lows.image mask).image index ↔ m ∈ lows.image mask := by
    constructor
    · intro h
      obtain ⟨m', hMem, hEq⟩ := Finset.mem_image.mp h
      obtain rfl := hIndex (Finset.mem_inter.mp hMem).1 hm hEq
      exact (Finset.mem_inter.mp hMem).2
    · intro h
      exact mem_image_of_mem index (Finset.mem_inter.mpr ⟨hm, h⟩)
  simp [maskPresenceAssignment, hAt, hImage]

theorem maskPresenceAssignment_at_mask_eq_true (lows : Finset Low) (mask : Low → Mask)
    (catalogue : Finset Mask) (index : Mask → Nat) (rows : Nat → Bool)
    (hIndex : Set.InjOn index (catalogue : Set Mask)) {m : Mask} (hm : m ∈ catalogue) :
    maskPresenceAssignment lows mask catalogue index rows (index m) = true ↔
      ∃ v ∈ lows, mask v = m := by
  rw [maskPresenceAssignment_at_mask lows mask catalogue index rows hIndex hm]
  simp [Finset.mem_image]

theorem maskPresenceAssignment_at_row (lows : Finset Low) (mask : Low → Mask)
    (catalogue : Finset Mask) (index : Mask → Nat) (rows : Nat → Bool)
    {v : Nat} (hv : v ∉ catalogue.image index) :
    maskPresenceAssignment lows mask catalogue index rows v = rows v := by
  simp [maskPresenceAssignment, hv]

/-- A guarded positive request follows from the physical budget when its signed guard is true. -/
theorem positive_mask_request_valid (lows : Finset Low) (mask : Low → Mask)
    (input : List Mask) (id : Mask → Nat) (assignment : Nat → Bool)
    (req : SequentialRequest) (cost : Low → ℕ)
    (hInput : req.input = input.map fun m => (id m, true))
    (hPresence : ∀ m ∈ input, assignment (id m) = decide (m ∈ lows.image mask))
    (hCharge : ∀ v ∈ lows, mask v ∈ input → input.count (mask v) ≤ cost v)
    (hBudget : (req.guard.map (literalValue assignment)).getD true = true →
      (∑ v ∈ lows, cost v) ≤ req.bound) :
    req.valid assignment := by
  have hCount : req.input.countP (literalValue assignment) =
      input.countP (fun m => decide (m ∈ lows.image mask)) := by
    rw [hInput, List.countP_map]
    apply List.countP_congr
    intro m hm
    simp [literalValue, hPresence m hm]
  have hPhysical := countP_maskPresence_le_physical lows mask input cost hCharge
  constructor
  · intro guard hg hTrue
    rw [hCount]
    apply hPhysical.trans
    exact hBudget (by simp [hg, hTrue])
  · intro hg
    rw [hCount]
    exact hPhysical.trans (hBudget (by simp [hg]))

theorem positive_mask_request_valid_of_catalogue (lows : Finset Low) (mask : Low → Mask)
    (input : List Mask) (catalogue : Finset Mask) (index : Mask → Nat)
    (rows : Nat → Bool) (req : SequentialRequest) (cost : Low → ℕ)
    (hIndex : Set.InjOn index (catalogue : Set Mask))
    (hInput : req.input = input.map fun m => (index m, true))
    (hCatalogue : ∀ m ∈ input, m ∈ catalogue)
    (hCharge : ∀ v ∈ lows, mask v ∈ input → input.count (mask v) ≤ cost v)
    (hBudget : (req.guard.map (literalValue
          (maskPresenceAssignment lows mask catalogue index rows))).getD true = true →
        (∑ v ∈ lows, cost v) ≤ req.bound) :
    req.valid (maskPresenceAssignment lows mask catalogue index rows) :=
  positive_mask_request_valid lows mask input index _ req cost hInput
    (fun m hm => maskPresenceAssignment_at_mask lows mask catalogue index rows hIndex (hCatalogue m hm))
    hCharge hBudget

/-- Distinct old-hit flags charge distinct discarded physical lows. -/
theorem positive_mask_request_valid_of_discard_set (lows discarded : Finset Low)
    (mask : Low → Mask) (input : List Mask) (id : Mask → Nat) (assignment : Nat → Bool)
    (req : SequentialRequest)
    (hInput : req.input = input.map fun m => (id m, true))
    (hPresence : ∀ m ∈ input, assignment (id m) = decide (m ∈ lows.image mask))
    (hNodup : input.Nodup)
    (hDiscarded : ∀ v ∈ lows, mask v ∈ input → v ∈ discarded)
    (hBudget : (req.guard.map (literalValue assignment)).getD true = true →
      discarded.card ≤ req.bound) :
    req.valid assignment := by
  classical
  let cost (v : Low) : ℕ := if v ∈ discarded then 1 else 0
  have hCharge : ∀ v ∈ lows, mask v ∈ input → input.count (mask v) ≤ cost v := by
    intro v hv hm
    rw [List.count_eq_one_of_mem hNodup hm]
    simp [cost, hDiscarded v hv hm]
  have hCost : (∑ v ∈ lows, cost v) ≤ discarded.card := by
    change (∑ v ∈ lows, if v ∈ discarded then (1 : ℕ) else 0) ≤ discarded.card
    rw [← Finset.sum_filter]
    simpa using Finset.card_le_card (show lows.filter (fun v => v ∈ discarded) ⊆ discarded
      from fun v hv => (Finset.mem_filter.mp hv).2)
  exact positive_mask_request_valid lows mask input id assignment req cost hInput hPresence
    hCharge (fun h => hCost.trans (hBudget h))

/-- Positional charges from omitted-low excess and retained-low contacts can be combined. -/
theorem positive_mask_request_valid_of_split_cost (lows : Finset Low) (mask : Low → Mask)
    (omitted retained : List Mask) (id : Mask → Nat) (assignment : Nat → Bool)
    (req : SequentialRequest) (omittedCost retainedCost : Low → ℕ)
    (hInput : req.input = (omitted ++ retained).map fun m => (id m, true))
    (hPresence : ∀ m ∈ omitted ++ retained, assignment (id m) = decide (m ∈ lows.image mask))
    (hOmitted : ∀ v ∈ lows, mask v ∈ omitted → omitted.count (mask v) ≤ omittedCost v)
    (hRetained : ∀ v ∈ lows, mask v ∈ retained → retained.count (mask v) ≤ retainedCost v)
    (hBudget : (req.guard.map (literalValue assignment)).getD true = true →
      (∑ v ∈ lows, omittedCost v) + (∑ v ∈ lows, retainedCost v) ≤ req.bound) :
    req.valid assignment := by
  apply positive_mask_request_valid lows mask (omitted ++ retained) id assignment req
    (fun v => omittedCost v + retainedCost v) hInput hPresence
  · intro v hv _
    rw [List.count_append]
    apply Nat.add_le_add
    · by_cases hm : mask v ∈ omitted
      · exact hOmitted v hv hm
      · simp [List.count_eq_zero.mpr hm]
    · by_cases hm : mask v ∈ retained
      · exact hRetained v hv hm
      · simp [List.count_eq_zero.mpr hm]
  · intro hActive
    rw [sum_add_distrib]
    exact hBudget hActive

end Erdos151.Order67
