import Order67GraphProjectionCNF
import Order67ResidualRootCut
import Order67SequentialLRAT

/-! CNF projection at a labeled root with fixed neighborhood and exterior graphs. -/
namespace Erdos151.Order67

open SimpleGraph Finset Std.Sat Std.Tactic.BVDecide.LRAT

def rootedCutVariable (s row column : Nat) : Nat := 1 + row * s + column

def rootedCutEdge {d s : Nat} (near far : Array Nat) (u v : Fin (1 + d + s)) : ProjectedGraphEdge :=
  if u.val = 0 then .fixed (decide (v.val ≤ d))
  else if v.val ≤ d then .fixed (residualRootAdj near (u.val - 1) (v.val - 1))
  else if d < u.val then .fixed (residualRootAdj far (u.val - (d + 1)) (v.val - (d + 1)))
  else .crossing (rootedCutVariable s (u.val - 1) (v.val - (d + 1)))

def rootedCutRow (s i : Nat) : List Nat := (List.range s).map (rootedCutVariable s i)

def rootedCutColumn (d s j : Nat) : List Nat := (List.range d).map fun i => rootedCutVariable s i j

private def upperRequest (vars : List Nat) (bound : Nat) : SequentialRequest :=
  ⟨vars.map fun v => (v, true), bound, none⟩

private def lowerRequest (vars : List Nat) (bound : Nat) : SequentialRequest :=
  ⟨vars.map fun v => (v, false), vars.length - bound, none⟩

def rootedCutRequests (d s minDegree : Nat) (far : Array Nat) (widths : List Nat) : List SequentialRequest :=
  ((List.range d).flatMap fun i =>
    [upperRequest (rootedCutRow s i) (widths[i]?.getD 0),
      lowerRequest (rootedCutRow s i) (widths[i]?.getD 0)]) ++
  ((List.range s).map fun j =>
    lowerRequest (rootedCutColumn d s j) (minDegree - residualRootNeighborDegree s far j))

def rootedCutFormula {d s : Nat} (near far : Array Nat) (widths : List Nat) (minDegree : Nat)
    (patterns : List (Bool × Finset (Fin (1 + d + s)))) : CNF Nat :=
  plainAndSequential (projectedForbiddenClauses (rootedCutEdge (d := d) (s := s) near far) patterns)
    (rootedCutRequests d s minDegree far widths) (d * s)

private theorem rooted_cut_variable_bounds {d s i j : Nat} (hi : i < d) (hj : j < s) :
    0 < rootedCutVariable s i j ∧ rootedCutVariable s i j ≤ d * s := by
  have h := Nat.mul_le_mul_right s (Nat.succ_le_of_lt hi)
  rw [Nat.succ_mul] at h
  unfold rootedCutVariable
  omega

private theorem rooted_cut_crossing_bounds {d s : Nat} {near far : Array Nat} {i j : Fin (1 + d + s)}
    {v : Nat} (h : rootedCutEdge (d := d) (s := s) near far i j = .crossing v) : 0 < v ∧ v ≤ d * s := by
  unfold rootedCutEdge at h
  split at h
  · contradiction
  · rename_i hi0
    split at h
    · contradiction
    · rename_i hjd
      split at h
      · contradiction
      · rename_i hid
        rw [← ProjectedGraphEdge.crossing.inj h]
        exact rooted_cut_variable_bounds (by omega) (by have hj := j.isLt; omega)

private theorem unguarded_request_bounds {base : Nat} (vars : List Nat) (sign : Bool) (bound : Nat)
    (hVars : ∀ v ∈ vars, 0 < v ∧ v ≤ base) :
    let req : SequentialRequest := ⟨vars.map fun v => (v, sign), bound, none⟩
    req.primary base ∧ req.positive := by
  have h (l : Literal Nat) (hl : l ∈ vars.map fun v => (v, sign)) : 0 < l.1 ∧ l.1 ≤ base := by
    obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hl
    exact hVars v hv
  exact ⟨⟨fun l hl => (h l hl).2, by simp⟩, ⟨fun l hl => (h l hl).1, by simp⟩⟩

private theorem rooted_cut_requests_bounds (d s minDegree : Nat) (far : Array Nat) (widths : List Nat) :
    ∀ r ∈ rootedCutRequests d s minDegree far widths, r.primary (d * s) ∧ r.positive := by
  have hRow (i : Nat) (hi : i < d) (v : Nat) (hv : v ∈ rootedCutRow s i) : 0 < v ∧ v ≤ d * s := by
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hv
    exact rooted_cut_variable_bounds hi (List.mem_range.mp hj)
  have hCol (j : Nat) (hj : j < s) (v : Nat) (hv : v ∈ rootedCutColumn d s j) : 0 < v ∧ v ≤ d * s := by
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    exact rooted_cut_variable_bounds (List.mem_range.mp hi) hj
  intro r hr
  simp only [rootedCutRequests, List.mem_append, List.mem_flatMap, List.mem_map] at hr
  rcases hr with ⟨i, hi, hCase⟩ | ⟨j, hj, rfl⟩
  · rcases List.mem_cons.mp hCase with rfl | hTail
    · exact unguarded_request_bounds _ _ _ (hRow i (List.mem_range.mp hi))
    · obtain rfl := List.mem_singleton.mp hTail
      exact unguarded_request_bounds _ _ _ (hRow i (List.mem_range.mp hi))
  · exact unguarded_request_bounds _ _ _ (hCol j (List.mem_range.mp hj))

private theorem upper_request_valid {a : Nat → Bool} {vars : List Nat} {bound : Nat}
    (h : vars.countP a ≤ bound) : (upperRequest vars bound).valid a := by
  simp [SequentialRequest.valid, upperRequest, List.countP_map, Function.comp_def, literalValue, h]

private theorem lower_request_valid {a : Nat → Bool} {vars : List Nat} {bound : Nat}
    (h : bound ≤ vars.countP a) : (lowerRequest vars bound).valid a := by
  have hCount := List.length_eq_countP_add_countP a (l := vars)
  constructor
  · simp [lowerRequest]
  · intro _
    have hSign (v : Nat) : (a v == false) = decide (¬ a v = true) := by
      cases a v <;> simp
    change (vars.map fun v => (v, false)).countP (literalValue a) ≤ vars.length - bound
    simp only [List.countP_map, Function.comp_def, literalValue, hSign]
    omega

private theorem rooted_cut_requests_valid {a : Nat → Bool} {d s minDegree : Nat} {far : Array Nat}
    {widths : List Nat} (hRow : ∀ i < d, (rootedCutRow s i).countP a = widths[i]?.getD 0)
    (hCol : ∀ j < s, minDegree ≤ residualRootNeighborDegree s far j + (rootedCutColumn d s j).countP a) :
    ∀ request ∈ rootedCutRequests d s minDegree far widths, request.valid a := by
  intro request hRequest
  simp only [rootedCutRequests, List.mem_append, List.mem_flatMap, List.mem_map] at hRequest
  rcases hRequest with ⟨i, hi, hCase⟩ | ⟨j, hj, rfl⟩
  · have h := hRow i (List.mem_range.mp hi)
    rcases List.mem_cons.mp hCase with rfl | hCase
    · exact upper_request_valid h.le
    · obtain rfl := List.mem_singleton.mp hCase
      exact lower_request_valid h.ge
  · exact lower_request_valid (Nat.sub_le_iff_le_add.mpr (by
      simpa [Nat.add_comm] using hCol j (List.mem_range.mp hj)))

/-- A rooted graph fit extends to a satisfying assignment of the exact
zero-indexed formula, so any proof of its unsatisfiability rules out the cut. -/
theorem no_rooted_cut_of_unsat {d s minDegree : Nat} {near far : Array Nat} {widths : List Nat}
    {patterns : List (Bool × Finset (Fin (1 + d + s)))} {G : SimpleGraph (Fin (1 + d + s))}
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (a : Nat → Bool)
    (hFit : ∀ i j, i < j → (G.Adj i j ↔ (rootedCutEdge (d := d) (s := s) near far i j).value a = true))
    (hRow : ∀ i < d, (rootedCutRow s i).countP a = widths[i]?.getD 0)
    (hCol : ∀ j < s, minDegree ≤ residualRootNeighborDegree s far j + (rootedCutColumn d s j).countP a)
    (hUnsat : (zeroIndexed (rootedCutFormula near far widths minDegree patterns)).Unsat) : False := by
  let edge := rootedCutEdge (d := d) (s := s) near far
  let plain := projectedForbiddenClauses edge patterns
  let requests := rootedCutRequests d s minDegree far widths
  have hVars (c : CNF.Clause Nat) (hc : c ∈ plain.clauses)
      (l : Literal Nat) (hl : l ∈ c) : 0 < l.1 ∧ l.1 ≤ d * s := by
    obtain ⟨i, j, h⟩ := projected_forbidden_clause_variable hc hl
    exact rooted_cut_crossing_bounds h
  have hRequests := rooted_cut_requests_bounds d s minDegree far widths
  obtain ⟨extended, _, hSat⟩ := plainAndSequential_sat plain requests (d * s) (d * s) a le_rfl
    (projected_forbidden_clauses_sat hG hGc edge a hFit patterns)
    (fun _ hc _ hl => (hVars _ hc _ hl).2) (fun _ hr => (hRequests _ hr).1)
    (rooted_cut_requests_valid hRow hCol)
  have hIndexed : (zeroIndexed (rootedCutFormula near far widths minDegree patterns)).Sat
      (fun v => extended (v + 1)) :=
    zeroIndexed_sat _ extended
      (fun _ hc _ hl => plainAndSequential_vars_pos plain requests (d * s)
        (fun _ hc _ hl => (hVars _ hc _ hl).1) (fun _ hr => (hRequests _ hr).2) hc hl) hSat
  have hFalse := hUnsat (fun v => extended (v + 1))
  simp [CNF.Sat, hFalse] at hIndexed

theorem no_rooted_cut_with_checked_refutation {d s minDegree : Nat} {near far : Array Nat} {widths : List Nat}
    {patterns : List (Bool × Finset (Fin (1 + d + s)))} {G : SimpleGraph (Fin (1 + d + s))}
    (hG : G.CliqueFree 4) (hGc : Gᶜ.CliqueFree 5) (a : Nat → Bool)
    (hFit : ∀ i j, i < j → (G.Adj i j ↔ (rootedCutEdge (d := d) (s := s) near far i j).value a = true))
    (hRow : ∀ i < d, (rootedCutRow s i).countP a = widths[i]?.getD 0)
    (hCol : ∀ j < s, minDegree ≤ residualRootNeighborDegree s far j + (rootedCutColumn d s j).countP a)
    (trace : Array IntAction)
    (hTrace : check trace (zeroIndexed (rootedCutFormula near far widths minDegree patterns))) : False :=
  no_rooted_cut_of_unsat hG hGc a hFit hRow hCol (check_sound trace _ hTrace)

end Erdos151.Order67
