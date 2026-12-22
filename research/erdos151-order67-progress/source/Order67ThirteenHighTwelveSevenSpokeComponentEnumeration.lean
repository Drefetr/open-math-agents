import Order67ThirteenHighTwelveEightTenComponentEnumeration
import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Finite path/cycle component checker for the seven-high support profile. -/

namespace Erdos151.Order67

open Finset

/-- Components are listed as `(length, isCycle)` pairs. -/
abbrev SevenTenComponentProfile := List (Nat × Bool)

abbrev SevenTenComponentPosition := EightTenComponentPosition

/-- The P7 coordinate map is the shared flattened component locator. -/
def sevenTenComponentLocateFrom := eightTenComponentLocateFrom

def sevenTenComponentLocate := eightTenComponentLocate

/-- Adjacency on flattened natural indices. -/
def sevenTenSameComponentAdjacent (a b : SevenTenComponentPosition) : Bool :=
  decide (a.component = b.component ∧
    (a.offset + 1 = b.offset ∨ b.offset + 1 = a.offset ∨
      (a.cycle = true ∧ b.cycle = true ∧
        ((a.offset = 0 ∧ b.offset + 1 = a.length) ∨
          (b.offset = 0 ∧ a.offset + 1 = a.length)))))

def sevenTenComponentAdjNat (P : SevenTenComponentProfile) (u v : Nat) : Bool :=
  match sevenTenComponentLocate P u, sevenTenComponentLocate P v with
  | some a, some b => sevenTenSameComponentAdjacent a b
  | _, _ => false

/-- Adjacency on the seven flattened vertices, for the relabeling bridge. -/
def sevenTenComponentAdj (P : SevenTenComponentProfile) (u v : Fin 7) : Bool :=
  sevenTenComponentAdjNat P u.val v.val

def sevenTenComponentVertexCount (P : SevenTenComponentProfile) : Nat :=
  (P.map Prod.fst).sum

def sevenTenComponentProfileValid (P : SevenTenComponentProfile) : Prop :=
  ∀ c ∈ P, 0 < c.1 ∧ (c.2 = true → 4 ≤ c.1)

def sevenTenCycleFlags (n : Nat) : List Bool :=
  if 4 ≤ n then [false,true] else [false]

/-- Bounded, structurally recursive generator; `fuel = total` covers all profiles. -/
def sevenTenComponentProfilesFuel : Nat → Nat → List SevenTenComponentProfile
  | 0, 0 => [[]]
  | 0, _+1 => []
  | _+1, 0 => [[]]
  | fuel+1, total+1 =>
      (List.range (total+1)).flatMap fun i =>
        let len := i+1
        (sevenTenCycleFlags len).flatMap fun cyc =>
          (sevenTenComponentProfilesFuel fuel (total+1-len)).map fun rest => (len,cyc)::rest

/-- All ordered path/cycle component patterns of total length `n`. -/
def sevenTenComponentProfiles (n : Nat) : List SevenTenComponentProfile :=
  sevenTenComponentProfilesFuel n n

theorem sevenTenComponentProfilesFuel_valid (fuel total : Nat) (P : SevenTenComponentProfile)
    (hP : P ∈ sevenTenComponentProfilesFuel fuel total) :
    sevenTenComponentProfileValid P ∧ sevenTenComponentVertexCount P = total := by
  induction fuel generalizing total P with
  | zero =>
      cases total with
      | zero => simp [sevenTenComponentProfilesFuel] at hP; subst P; simp [sevenTenComponentProfileValid,sevenTenComponentVertexCount]
      | succ total => simp [sevenTenComponentProfilesFuel] at hP
  | succ fuel ih =>
      cases total with
      | zero => simp [sevenTenComponentProfilesFuel] at hP; subst P; simp [sevenTenComponentProfileValid,sevenTenComponentVertexCount]
      | succ total =>
          simp only [sevenTenComponentProfilesFuel,List.mem_flatMap] at hP
          obtain ⟨i,hi,hRest⟩ := hP
          let len := i+1
          have hLenLe : len ≤ total+1 := by
            dsimp [len]
            exact Nat.succ_le_of_lt (List.mem_range.mp hi)
          simp only [sevenTenCycleFlags] at hRest
          obtain ⟨cyc,hcyc,hTail⟩ := hRest
          simp only [List.mem_map] at hTail
          obtain ⟨tail,htail,heq⟩ := hTail
          subst P
          have hTailResult := ih (total+1-len) tail htail
          have hTailSize : sevenTenComponentVertexCount tail = total+1-len := hTailResult.2
          have hTailValid := hTailResult.1
          constructor
          · intro c hc
            simp only [List.mem_cons] at hc
            rcases hc with rfl | hc
            · constructor
              · dsimp [len]
                omega
              · intro hCycle
                change cyc = true at hCycle
                rw [hCycle] at hcyc
                simp [sevenTenCycleFlags] at hcyc
                split at hcyc <;> simp_all
            · exact hTailValid c hc
          · change len + sevenTenComponentVertexCount tail = total+1
            rw [hTailSize]
            omega

theorem sevenTenComponentProfiles_valid (n : Nat) (P : SevenTenComponentProfile)
    (hP : P ∈ sevenTenComponentProfiles n) :
    sevenTenComponentProfileValid P ∧ sevenTenComponentVertexCount P = n := by
  exact sevenTenComponentProfilesFuel_valid n n P hP

theorem sevenTenComponentProfile_mem_profilesFuel {fuel total : Nat} {P : SevenTenComponentProfile}
    (hSize : sevenTenComponentVertexCount P = total)
    (hValid : sevenTenComponentProfileValid P) (hBound : total ≤ fuel) :
    P ∈ sevenTenComponentProfilesFuel fuel total := by
  induction P generalizing fuel total with
  | nil =>
      have : total = 0 := by simpa [sevenTenComponentVertexCount] using hSize.symm
      subst total
      cases fuel <;> change [] ∈ [[]] <;> simp
  | cons head tail ih =>
      obtain ⟨len,cyc⟩ := head
      have hHeadValid := hValid (len,cyc) (by simp)
      have hTailValid : sevenTenComponentProfileValid tail := by
        intro c hc
        exact hValid c (by simp [hc])
      have hLenPositive : 0 < len := hHeadValid.1
      have hEq : len + sevenTenComponentVertexCount tail = total := by
        simpa [sevenTenComponentVertexCount] using hSize
      have hLenLe : len ≤ total := by omega
      have hTailSize : sevenTenComponentVertexCount tail = total-len := by omega
      have hCycleMem : cyc ∈ sevenTenCycleFlags len := by
        by_cases hFour : 4 ≤ len
        · simp [sevenTenCycleFlags,hFour]
        · have hFalse : cyc = false := by
            cases cyc <;> simp_all
          simp [sevenTenCycleFlags,hFour,hFalse]
      cases fuel with
      | zero => omega
      | succ fuel =>
        cases total with
        | zero => omega
        | succ total =>
          have hTailBound : total+1-len ≤ fuel := by omega
          have hTailMem := ih (fuel := fuel) (total := total+1-len) hTailSize hTailValid hTailBound
          change (len,cyc)::tail ∈ sevenTenComponentProfilesFuel (fuel+1) (total+1)
          simp only [sevenTenComponentProfilesFuel,List.mem_flatMap]
          refine ⟨len-1,List.mem_range.mpr ?_,?_⟩
          · omega
          refine ⟨cyc, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hCycleMem,?_⟩
          simp only [List.mem_map]
          have hLen : len-1+1 = len := Nat.sub_add_cancel (by omega : 1 ≤ len)
          exact ⟨tail, by simpa [hLen] using hTailMem, by simp [hLen]⟩

theorem sevenTenComponentProfile_mem_profiles {n : Nat} {P : SevenTenComponentProfile}
    (hSize : sevenTenComponentVertexCount P = n)
    (hValid : sevenTenComponentProfileValid P) :
    P ∈ sevenTenComponentProfiles n := by
  exact sevenTenComponentProfile_mem_profilesFuel hSize hValid (by omega)

def sevenTenIndependent (P : SevenTenComponentProfile) (S : Finset (Fin 7)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → sevenTenComponentAdj P u v = false

def sevenTenMaskHas (mask v : Nat) : Bool := Nat.testBit mask v

def sevenTenComponentEdges (P : SevenTenComponentProfile) : List (Nat × Nat) :=
  (List.range 7).flatMap fun u =>
    ((List.range 7).filter fun v => sevenTenComponentAdjNat P u v).map fun v => (u,v)

def sevenTenMaskIndependent (edges : List (Nat × Nat)) (mask : Nat) : Bool :=
  edges.all fun e =>
    !(sevenTenMaskHas mask e.1 && sevenTenMaskHas mask e.2)

def sevenTenMaskSupport (edges : List (Nat × Nat)) (p mask : Nat) : Bool :=
  mask < 128 && !sevenTenMaskHas mask p && sevenTenMaskIndependent edges mask &&
    (edges.filter fun e => e.1 = p).all fun e =>
      sevenTenMaskHas mask e.2

/-! The matching profile below is the cheap upper bound used by the seven-vertex
checker.  Deleting `p` leaves paths; pair consecutive vertices in each path. -/

def sevenTenOrdinaryMatchingCount : SevenTenComponentProfile → Nat
  | [] => 0
  | (len,cyc)::tail => (if cyc then (len+1)/2 else len/2) + sevenTenOrdinaryMatchingCount tail

def sevenTenMatchingCountFrom : Nat → Nat → SevenTenComponentProfile → Nat
  | _, _, [] => 0
  | target, offset, (len,cyc)::tail =>
      if target = 0 then
        (if cyc then (len-1)/2 else offset/2 + (len-offset-1)/2) +
          sevenTenOrdinaryMatchingCount tail
      else (if cyc then (len+1)/2 else len/2) +
          sevenTenMatchingCountFrom (target-1) offset tail

/-- Number of disjoint adjacent pairs after deleting the specified profile vertex. -/
def sevenTenMatchingCountAt (P : SevenTenComponentProfile) (p : Nat) : Nat :=
  match sevenTenComponentLocate P p with
  | none => 0
  | some pos => sevenTenMatchingCountFrom pos.component pos.offset P

/-- Matching upper bound on an independent support in the six remaining vertices. -/
def sevenTenAlphaAt (P : SevenTenComponentProfile) (p : Nat) : Nat :=
  6 - sevenTenMatchingCountAt P p

def sevenTenAlphaMaskSearch (P : SevenTenComponentProfile) (p : Nat) : Nat :=
  let edges := sevenTenComponentEdges P
  ((List.range 128).filter (sevenTenMaskSupport edges p)).foldl
    (fun best mask => max best ((List.range 7).filter (sevenTenMaskHas mask)).length) 0

/-- Degree of the profile vertex from its path/cycle component data. -/
def sevenTenDegreeAt (P : SevenTenComponentProfile) (p : Nat) : Nat :=
  match sevenTenComponentLocate P p with
  | none => 0
  | some pos =>
      if pos.cycle then 2
      else if pos.length = 1 then 0
      else if pos.offset = 0 ∨ pos.offset + 1 = pos.length then 1
      else 2

def sevenTenDeficitAt (P : SevenTenComponentProfile) (p : Nat) : Nat :=
  max (2 - sevenTenDegreeAt P p) (6 - sevenTenAlphaAt P p)

def sevenTenDeficitValues (P : SevenTenComponentProfile) : List Nat :=
  (List.range 7).map (sevenTenDeficitAt P)

def sevenTenDeficitStats (P : SevenTenComponentProfile) : Nat × Nat × Bool :=
  let values := sevenTenDeficitValues P
  (values.sum, values.foldl max 0, values.all (fun d => decide (d ≤ 2)))

def sevenTenDeficitSum (P : SevenTenComponentProfile) : Nat :=
  (sevenTenDeficitStats P).1

def sevenTenDeficitMax (P : SevenTenComponentProfile) : Nat :=
  (sevenTenDeficitStats P).2.1

def sevenTenNumericallyFeasible (P : SevenTenComponentProfile) : Bool :=
  let stats := sevenTenDeficitStats P
  stats.2.2 && decide (28 + stats.1 ≤ 45 - 2 * stats.2.1)

def sevenTenAcceptedProfiles : List SevenTenComponentProfile :=
  (sevenTenComponentProfiles 7).filter fun P => sevenTenNumericallyFeasible P

def sevenTenP2FiveIsolates : SevenTenComponentProfile :=
  [(2,false),(1,false),(1,false),(1,false),(1,false),(1,false)]
def sevenTenP3FourIsolates : SevenTenComponentProfile :=
  [(3,false),(1,false),(1,false),(1,false),(1,false)]
def sevenTenTwoP2ThreeIsolates : SevenTenComponentProfile :=
  [(2,false),(2,false),(1,false),(1,false),(1,false)]
def sevenTenP4ThreeIsolates : SevenTenComponentProfile :=
  [(4,false),(1,false),(1,false),(1,false)]
def sevenTenP3P2TwoIsolates : SevenTenComponentProfile :=
  [(3,false),(2,false),(1,false),(1,false)]
def sevenTenP5TwoIsolates : SevenTenComponentProfile :=
  [(5,false),(1,false),(1,false)]
def sevenTenTwoP3OneIsolate : SevenTenComponentProfile :=
  [(3,false),(3,false),(1,false)]
def sevenTenC4ThreeIsolates : SevenTenComponentProfile :=
  [(4,true),(1,false),(1,false),(1,false)]

def sevenTenCandidateProfiles : List SevenTenComponentProfile :=
  [sevenTenP2FiveIsolates, sevenTenP3FourIsolates, sevenTenTwoP2ThreeIsolates,
   sevenTenP4ThreeIsolates, sevenTenP3P2TwoIsolates, sevenTenP5TwoIsolates,
   sevenTenTwoP3OneIsolate, sevenTenC4ThreeIsolates]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
theorem sevenTenAcceptedProfiles_shapes (P : SevenTenComponentProfile)
    (hP : P ∈ sevenTenAcceptedProfiles) :
    P.Perm sevenTenP2FiveIsolates ∨ P.Perm sevenTenP3FourIsolates ∨
    P.Perm sevenTenTwoP2ThreeIsolates ∨ P.Perm sevenTenP4ThreeIsolates ∨
    P.Perm sevenTenP3P2TwoIsolates ∨ P.Perm sevenTenP5TwoIsolates ∨
    P.Perm sevenTenTwoP3OneIsolate ∨ P.Perm sevenTenC4ThreeIsolates := by
  revert P
  decide

theorem sevenTenNumericalProfiles_are_eight_shapes (P : SevenTenComponentProfile)
    (hValid : sevenTenComponentProfileValid P)
    (hSize : sevenTenComponentVertexCount P = 7)
    (hFeasible : sevenTenNumericallyFeasible P = true) :
    P.Perm sevenTenP2FiveIsolates ∨ P.Perm sevenTenP3FourIsolates ∨
    P.Perm sevenTenTwoP2ThreeIsolates ∨ P.Perm sevenTenP4ThreeIsolates ∨
    P.Perm sevenTenP3P2TwoIsolates ∨ P.Perm sevenTenP5TwoIsolates ∨
    P.Perm sevenTenTwoP3OneIsolate ∨ P.Perm sevenTenC4ThreeIsolates := by
  have hMem := sevenTenComponentProfile_mem_profiles hSize hValid
  have hAccepted : P ∈ sevenTenAcceptedProfiles := by
    simp [sevenTenAcceptedProfiles,hMem,hFeasible]
  exact sevenTenAcceptedProfiles_shapes P hAccepted

#print axioms sevenTenComponentProfiles_valid
#print axioms sevenTenComponentProfile_mem_profiles
#print axioms sevenTenAcceptedProfiles_shapes
#print axioms sevenTenNumericalProfiles_are_eight_shapes

end Erdos151.Order67
