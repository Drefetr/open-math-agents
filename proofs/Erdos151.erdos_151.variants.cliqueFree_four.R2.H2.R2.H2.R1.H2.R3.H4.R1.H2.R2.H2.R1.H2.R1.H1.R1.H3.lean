import OMAReductions.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1
import Mathlib.Data.List.Count

/-! Each support is a triangle-free eight-bit mask. A bounded search on the
first uncovered forced pair is complete by induction on the number of pairs.
A separate local incidence check handles a vertex with just one slot left. -/

namespace NineAnchorCover

def graph : Fin 3 → Array Nat := ![#[242,205,170,86,105,149,27,39],
  #[240,204,170,86,105,149,27,39], #[236,220,179,115,46,29,139,71]]

def adj (rows : Array Nat) (u v : Nat) := (rows[u]?.getD 0).testBit v

def edges (rows : Array Nat) := ((List.range 8).product (List.range 8)).filter fun (u,v) =>
  decide (u < v) && adj rows u v

def triangles (rows : Array Nat) := (edges rows).flatMap fun (u,v) => (List.range 8).filterMap fun w =>
  if v < w ∧ adj rows u w ∧ adj rows v w then some (u,v,w) else none

def eightCoverPairs (rows : Array Nat) := (edges rows).filter fun (u,v) =>
  (List.range 8).any (fun w => adj rows u w && adj rows v w) &&
  (List.range 8).any (fun w => !adj rows u w && !adj rows v w)

def eightCoverContains (mask : Nat) (p : Nat × Nat) := mask.testBit p.1 && mask.testBit p.2

def eightCoverLarge (m : Nat) := decide (3 ≤ ((List.range 8).filter m.testBit).length)

def eightCoverOptions (rows : Array Nat) := (List.range 256).filter fun m =>
  (triangles rows).all fun (u,v,w) => !(m.testBit u && m.testBit v && m.testBit w)

def eightCoverCost (mask : Nat) (v : Fin 8) : Nat :=
  if mask.testBit v.val then 1 else 0

def eightCoverLargeCost (mask : Nat) : Nat :=
  if eightCoverLarge mask then 1 else 0

/-- Every step covers the first outstanding pair, consuming one capacity at
each included vertex and one large-support allowance where applicable. -/
def eightCoverSearchWith (options : List Nat) : Nat → List (Nat × Nat) → (Fin 8 → Nat) → Nat → Bool
  | _, [], _, _ => true
  | 0, _ :: _, _, _ => false
  | fuel + 1, p :: rest, capacity, largeBudget =>
      options.any fun mask =>
        eightCoverContains mask p &&
        (List.finRange 8).all (fun v => decide (eightCoverCost mask v ≤ capacity v)) &&
        decide (eightCoverLargeCost mask ≤ largeBudget) &&
        eightCoverSearchWith options fuel (rest.filter fun q => !eightCoverContains mask q)
          (fun v => capacity v - eightCoverCost mask v)
          (largeBudget - eightCoverLargeCost mask)

/-- The mask counts in a supplied support list exactly express its remaining
per-vertex and large-support capacities. -/
theorem eight_cover_search_complete_with (options : List Nat) (fuel : Nat)
    (pairs : List (Nat × Nat)) (capacity : Fin 8 → Nat) (largeBudget : Nat)
    (supports : List Nat) (hFuel : pairs.length ≤ fuel)
    (hOptions : ∀ m ∈ supports, m ∈ options)
    (hCover : ∀ p ∈ pairs, ∃ m ∈ supports, eightCoverContains m p = true)
    (hCapacity : ∀ v : Fin 8, supports.countP (fun m => m.testBit v.val) ≤ capacity v)
    (hLarge : supports.countP eightCoverLarge ≤ largeBudget) :
    eightCoverSearchWith options fuel pairs capacity largeBudget = true := by
  induction fuel generalizing pairs capacity largeBudget supports with
  | zero =>
      have hp : pairs = [] := List.length_eq_zero_iff.mp (by omega)
      simp [hp, eightCoverSearchWith]
  | succ fuel ih =>
      cases pairs with
      | nil => simp [eightCoverSearchWith]
      | cons p rest =>
          obtain ⟨mask, hm, hmCover⟩ := hCover p (by simp)
          have hFits (v : Fin 8) : eightCoverCost mask v ≤ capacity v := by
            by_cases hb : mask.testBit v.val = true
            · have hPos : 0 < supports.countP (fun m => m.testBit v.val) :=
                List.countP_pos_iff.mpr ⟨mask, hm, hb⟩
              simp only [eightCoverCost, hb, ↓reduceIte]
              have := hCapacity v
              omega
            · have hz : mask.testBit v.val = false := Bool.eq_false_iff.mpr hb
              simp [eightCoverCost, hz]
          have hFitsLarge : eightCoverLargeCost mask ≤ largeBudget := by
            by_cases hb : eightCoverLarge mask = true
            · have hPos : 0 < supports.countP eightCoverLarge :=
                List.countP_pos_iff.mpr ⟨mask, hm, hb⟩
              simp only [eightCoverLargeCost, hb, ↓reduceIte]
              omega
            · have hz : eightCoverLarge mask = false := Bool.eq_false_iff.mpr hb
              simp [eightCoverLargeCost, hz]
          have hNextFuel : (rest.filter fun q => !eightCoverContains mask q).length ≤ fuel := by
            have h := List.length_filter_le (l := rest) (p := fun q => !eightCoverContains mask q)
            simp only [List.length_cons] at hFuel
            omega
          have hNextOptions : ∀ m ∈ supports.erase mask, m ∈ options := by
            intro m hmem
            exact hOptions m (List.mem_of_mem_erase hmem)
          have hNextCover : ∀ q ∈ rest.filter (fun q => !eightCoverContains mask q),
              ∃ m ∈ supports.erase mask, eightCoverContains m q = true := by
            intro q hq
            have hqRest := (List.mem_filter.mp hq).1
            have hqMiss : eightCoverContains mask q = false := by
              simpa using (List.mem_filter.mp hq).2
            obtain ⟨m, hm', hmc⟩ := hCover q (by simp [hqRest])
            have hne : m ≠ mask := by
              intro he
              subst m
              simp [hqMiss] at hmc
            exact ⟨m, (List.mem_erase_of_ne hne).mpr hm', hmc⟩
          have hNextCapacity (v : Fin 8) :
              (supports.erase mask).countP (fun m => m.testBit v.val) ≤
                capacity v - eightCoverCost mask v := by
            rw [List.countP_erase]
            by_cases hb : mask.testBit v.val = true
            · have hPos : 0 < supports.countP (fun m => m.testBit v.val) :=
                List.countP_pos_iff.mpr ⟨mask, hm, hb⟩
              have h := hCapacity v
              simp [hm, hb, eightCoverCost]
              omega
            · have hz : mask.testBit v.val = false := Bool.eq_false_iff.mpr hb
              simpa [hm, hz, eightCoverCost] using hCapacity v
          have hNextLarge : (supports.erase mask).countP eightCoverLarge ≤
              largeBudget - eightCoverLargeCost mask := by
            rw [List.countP_erase]
            by_cases hb : eightCoverLarge mask = true
            · have hPos : 0 < supports.countP eightCoverLarge :=
                List.countP_pos_iff.mpr ⟨mask, hm, hb⟩
              simp [hm, hb, eightCoverLargeCost]
              omega
            · have hz : eightCoverLarge mask = false := Bool.eq_false_iff.mpr hb
              simpa [hm, hz, eightCoverLargeCost] using hLarge
          have hRec := ih (rest.filter fun q => !eightCoverContains mask q)
            (fun v => capacity v - eightCoverCost mask v)
            (largeBudget - eightCoverLargeCost mask) (supports.erase mask)
            hNextFuel hNextOptions hNextCover hNextCapacity hNextLarge
          simp only [eightCoverSearchWith, List.any_eq_true]
          refine ⟨mask, hOptions mask hm, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          exact ⟨⟨⟨hmCover, List.all_eq_true.mpr (fun v _ => of_decide_eq_true (by simpa using hFits v))⟩,
            hFitsLarge⟩, hRec⟩


/-- Search specialized to the triangle-free mask options of a graph. -/
def eightCoverSearch (rows : Array Nat) : Nat → List (Nat × Nat) → (Fin 8 → Nat) → Nat → Bool :=
  eightCoverSearchWith (eightCoverOptions rows)

theorem eight_cover_search_complete (rows : Array Nat) (fuel : Nat)
    (pairs : List (Nat × Nat)) (capacity : Fin 8 → Nat) (largeBudget : Nat)
    (supports : List Nat) (hFuel : pairs.length ≤ fuel)
    (hOptions : ∀ m ∈ supports, m ∈ eightCoverOptions rows)
    (hCover : ∀ p ∈ pairs, ∃ m ∈ supports, eightCoverContains m p = true)
    (hCapacity : ∀ v : Fin 8, supports.countP (fun m => m.testBit v.val) ≤ capacity v)
    (hLarge : supports.countP eightCoverLarge ≤ largeBudget) :
    eightCoverSearch rows fuel pairs capacity largeBudget = true :=
  eight_cover_search_complete_with (eightCoverOptions rows) fuel pairs capacity largeBudget supports
    hFuel hOptions hCover hCapacity hLarge

/-- A failed executable cover rules out every support list satisfying the
same coverage and capacity conditions. -/
theorem eight_cover_no_witness_of_search_false (rows : Array Nat)
    (capacity : Fin 8 → Nat) (largeBudget : Nat)
    (hFalse : eightCoverSearch rows (eightCoverPairs rows).length
      (eightCoverPairs rows) capacity largeBudget = false) :
    ¬ ∃ supports : List Nat,
      (∀ m ∈ supports, m ∈ eightCoverOptions rows) ∧
      (∀ p ∈ eightCoverPairs rows, ∃ m ∈ supports, eightCoverContains m p = true) ∧
      (∀ v : Fin 8, supports.countP (fun m => m.testBit v.val) ≤ capacity v) ∧
      supports.countP eightCoverLarge ≤ largeBudget := by
  rintro ⟨supports, hOptions, hCover, hCapacity, hLarge⟩
  have h := eight_cover_search_complete rows _ _ _ _ supports (Nat.le_refl _)
    hOptions hCover hCapacity hLarge
  rw [hFalse] at h
  contradiction


/-- A forced pair is incident to the designated vertex. -/
def eightCoverIncident (v : Fin 8) (p : Nat × Nat) : Bool :=
  decide (p.1 = v.val ∨ p.2 = v.val)

/-- Every vertex has a forced pair, and every allowable support using it
misses at least one of its forced pairs. -/
def eightCoverLocalBlockedWith (options : List Nat) (pairs : List (Nat × Nat)) : Bool :=
  (List.finRange 8).all fun v =>
    pairs.any (eightCoverIncident v) &&
    options.all fun m => !m.testBit v.val ||
      pairs.any (fun p => eightCoverIncident v p && !eightCoverContains m p)

def eightCoverLocalBlocked (rows : Array Nat) : Bool :=
  eightCoverLocalBlockedWith (eightCoverOptions rows) (eightCoverPairs rows)

private theorem eight_cover_incident_bit {v : Fin 8} {p : Nat × Nat} {m : Nat}
    (hi : eightCoverIncident v p = true) (hc : eightCoverContains m p = true) :
    m.testBit v.val = true := by
  simp only [eightCoverIncident, decide_eq_true_eq] at hi
  simp only [eightCoverContains, Bool.and_eq_true] at hc
  rcases hi with h | h <;> simp_all

private theorem eight_cover_unique_countP {p : Nat → Bool} {supports : List Nat} {m n : Nat}
    (hCount : supports.countP p ≤ 1) (hm : m ∈ supports) (hn : n ∈ supports)
    (hmp : p m = true) (hnp : p n = true) : m = n := by
  by_contra hne
  have hn' : n ∈ supports.erase m := (List.mem_erase_of_ne (Ne.symm hne)).mpr hn
  have hp : 0 < (supports.erase m).countP p := List.countP_pos_iff.mpr ⟨n, hn', hnp⟩
  rw [List.countP_erase] at hp
  simp [hm, hmp] at hp
  omega

/-- If an initial use leaves at most one slot at a vertex, the local blocked
certificate excludes any covering support list, for every large-support budget. -/
theorem eight_cover_preused_of_local_blocked (rows : Array Nat)
    (hBlocked : eightCoverLocalBlocked rows = true) (v : Fin 8)
    (capacity : Fin 8 → Nat) (largeBudget : Nat) (hSlot : capacity v ≤ 1) :
    ¬ ∃ supports : List Nat,
      (∀ m ∈ supports, m ∈ eightCoverOptions rows) ∧
      (∀ p ∈ eightCoverPairs rows, ∃ m ∈ supports, eightCoverContains m p = true) ∧
      (∀ w : Fin 8, supports.countP (fun m => m.testBit w.val) ≤ capacity w) ∧
      supports.countP eightCoverLarge ≤ largeBudget := by
  rintro ⟨supports, hOptions, hCover, hCapacity, _⟩
  have hv := List.all_eq_true.mp hBlocked v (List.mem_finRange v)
  simp only [Bool.and_eq_true] at hv
  obtain ⟨p, hp, hpv⟩ := List.any_eq_true.mp hv.1
  obtain ⟨m, hm, hmp⟩ := hCover p hp
  have hmv := eight_cover_incident_bit hpv hmp
  have hOne : supports.countP (fun m => m.testBit v.val) ≤ 1 := by
    have := hCapacity v
    omega
  have hMiss := List.all_eq_true.mp hv.2 m (hOptions m hm)
  simp only [hmv, Bool.not_true, Bool.false_or] at hMiss
  obtain ⟨q, hq, hqData⟩ := List.any_eq_true.mp hMiss
  simp only [Bool.and_eq_true] at hqData
  have hqv : eightCoverIncident v q = true := hqData.1
  have hqm : eightCoverContains m q = false := by simpa using hqData.2
  obtain ⟨n, hn, hnq⟩ := hCover q hq
  have hnv := eight_cover_incident_bit hqv hnq
  have heq := eight_cover_unique_countP hOne hm hn hmv hnv
  subst n
  simp [hqm] at hnq


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Every usable support at every vertex misses some forced incident pair. -/
theorem eight_cover_local_blocked_certificate :
    ∀ i : Fin 3, eightCoverLocalBlocked (graph i) = true := by
  decide +kernel

/-- A pre-used vertex makes the forced-pair support requirements impossible. -/
theorem eight_cover_preused_impossible (i : Fin 3) (v : Fin 8)
    (capacity : Fin 8 → Nat) (largeBudget : Nat) (hSlot : capacity v ≤ 1) :
    ¬ ∃ supports : List Nat,
      (∀ m ∈ supports, m ∈ eightCoverOptions (graph i)) ∧
      (∀ p ∈ eightCoverPairs (graph i),
        ∃ m ∈ supports, eightCoverContains m p = true) ∧
      (∀ w : Fin 8, supports.countP (fun m => m.testBit w.val) ≤ capacity w) ∧
      supports.countP eightCoverLarge ≤ largeBudget :=
  eight_cover_preused_of_local_blocked (graph i)
    (eight_cover_local_blocked_certificate i) v capacity largeBudget hSlot


set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- With two slots per vertex, at most two large supports cannot cover all
forced pairs of any of the three graphs. -/
theorem eight_cover_two_large_search_certificate :
    ∀ i : Fin 3, eightCoverSearch (graph i)
      (eightCoverPairs (graph i)).length (eightCoverPairs (graph i))
      (fun _ => 2) 2 = false := by
  decide +kernel

/-- Semantic form of the two-large-support exclusion. -/
theorem eight_cover_two_large_impossible (i : Fin 3) :
    ¬ ∃ supports : List Nat,
      (∀ m ∈ supports, m ∈ eightCoverOptions (graph i)) ∧
      (∀ p ∈ eightCoverPairs (graph i),
        ∃ m ∈ supports, eightCoverContains m p = true) ∧
      (∀ w : Fin 8, supports.countP (fun m => m.testBit w.val) ≤ 2) ∧
      supports.countP eightCoverLarge ≤ 2 :=
  eight_cover_no_witness_of_search_false (graph i) (fun _ => 2) 2
    (eight_cover_two_large_search_certificate i)


end NineAnchorCover

open NineAnchorCover in
theorem OMA.solution : OMA.R_Erdos151_erdos_151_variants_cliqueFree_four_R2_H2_R2_H2_R1_H2_R3_H4_R1_H2_R2_H2_R1_H2_R1_H1_R1.H3 := by
  intro i
  exact ⟨fun x => eight_cover_preused_impossible i x (fun y => if y = x then 1 else 2) 8 (by simp),
    eight_cover_two_large_impossible i⟩
