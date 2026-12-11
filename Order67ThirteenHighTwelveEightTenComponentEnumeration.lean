import Mathlib.Data.Fin.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic

/-! Finite path/cycle component checker for the eight-high support profile. -/

namespace Erdos151.Order67

open Finset

/-- Components are listed as `(length, isCycle)` pairs. -/
abbrev EightTenComponentProfile := List (Nat × Bool)

structure EightTenComponentPosition where
  component : Nat
  length : Nat
  cycle : Bool
  offset : Nat
  deriving DecidableEq, Repr

def eightTenComponentLocateFrom : Nat → EightTenComponentProfile → Nat → Option EightTenComponentPosition
  | _, [], _ => none
  | i, (len,cyc)::rest, v =>
      if v < len then some ⟨i,len,cyc,v⟩
      else eightTenComponentLocateFrom (i+1) rest (v-len)

/-- Locate a flattened natural vertex in its component. -/
def eightTenComponentLocate (P : EightTenComponentProfile) (v : Nat) :
    Option EightTenComponentPosition := eightTenComponentLocateFrom 0 P v

/-- Adjacency on flattened natural indices. -/
def eightTenSameComponentAdjacent (a b : EightTenComponentPosition) : Bool :=
  decide (a.component = b.component ∧
    (a.offset + 1 = b.offset ∨ b.offset + 1 = a.offset ∨
      (a.cycle = true ∧ b.cycle = true ∧
        ((a.offset = 0 ∧ b.offset + 1 = a.length) ∨
          (b.offset = 0 ∧ a.offset + 1 = a.length)))))

def eightTenComponentAdjNat (P : EightTenComponentProfile) (u v : Nat) : Bool :=
  match eightTenComponentLocate P u, eightTenComponentLocate P v with
  | some a, some b => eightTenSameComponentAdjacent a b
  | _, _ => false

/-- Adjacency on the eight flattened vertices, for the relabeling bridge. -/
def eightTenComponentAdj (P : EightTenComponentProfile) (u v : Fin 8) : Bool :=
  eightTenComponentAdjNat P u.val v.val

def eightTenComponentVertexCount (P : EightTenComponentProfile) : Nat :=
  (P.map Prod.fst).sum

def eightTenComponentProfileValid (P : EightTenComponentProfile) : Prop :=
  ∀ c ∈ P, 0 < c.1 ∧ (c.2 = true → 4 ≤ c.1)

def eightTenCycleFlags (n : Nat) : List Bool :=
  if 4 ≤ n then [false,true] else [false]

/-- Bounded, structurally recursive generator; `fuel = total` covers all profiles. -/
def eightTenComponentProfilesFuel : Nat → Nat → List EightTenComponentProfile
  | 0, 0 => [[]]
  | 0, _+1 => []
  | _+1, 0 => [[]]
  | fuel+1, total+1 =>
      (List.range (total+1)).flatMap fun i =>
        let len := i+1
        (eightTenCycleFlags len).flatMap fun cyc =>
          (eightTenComponentProfilesFuel fuel (total+1-len)).map fun rest => (len,cyc)::rest

/-- All ordered path/cycle component patterns of total length `n`. -/
def eightTenComponentProfiles (n : Nat) : List EightTenComponentProfile :=
  eightTenComponentProfilesFuel n n

theorem eightTenComponentProfilesFuel_valid (fuel total : Nat) (P : EightTenComponentProfile)
    (hP : P ∈ eightTenComponentProfilesFuel fuel total) :
    eightTenComponentProfileValid P ∧ eightTenComponentVertexCount P = total := by
  induction fuel generalizing total P with
  | zero =>
      cases total with
      | zero => simp [eightTenComponentProfilesFuel] at hP; subst P; simp [eightTenComponentProfileValid,eightTenComponentVertexCount]
      | succ total => simp [eightTenComponentProfilesFuel] at hP
  | succ fuel ih =>
      cases total with
      | zero => simp [eightTenComponentProfilesFuel] at hP; subst P; simp [eightTenComponentProfileValid,eightTenComponentVertexCount]
      | succ total =>
          simp only [eightTenComponentProfilesFuel,List.mem_flatMap] at hP
          obtain ⟨i,hi,hRest⟩ := hP
          let len := i+1
          have hLenLe : len ≤ total+1 := by
            dsimp [len]
            exact Nat.succ_le_of_lt (List.mem_range.mp hi)
          simp only [eightTenCycleFlags] at hRest
          obtain ⟨cyc,hcyc,hTail⟩ := hRest
          simp only [List.mem_map] at hTail
          obtain ⟨tail,htail,heq⟩ := hTail
          subst P
          have hTailResult := ih (total+1-len) tail htail
          have hTailSize : eightTenComponentVertexCount tail = total+1-len := hTailResult.2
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
                simp [eightTenCycleFlags] at hcyc
                split at hcyc <;> simp_all
            · exact hTailValid c hc
          · change len + eightTenComponentVertexCount tail = total+1
            rw [hTailSize]
            omega

theorem eightTenComponentProfiles_valid (n : Nat) (P : EightTenComponentProfile)
    (hP : P ∈ eightTenComponentProfiles n) :
    eightTenComponentProfileValid P ∧ eightTenComponentVertexCount P = n := by
  exact eightTenComponentProfilesFuel_valid n n P hP

theorem eightTenComponentProfile_mem_profilesFuel {fuel total : Nat} {P : EightTenComponentProfile}
    (hSize : eightTenComponentVertexCount P = total)
    (hValid : eightTenComponentProfileValid P) (hBound : total ≤ fuel) :
    P ∈ eightTenComponentProfilesFuel fuel total := by
  induction P generalizing fuel total with
  | nil =>
      have : total = 0 := by simpa [eightTenComponentVertexCount] using hSize.symm
      subst total
      cases fuel <;> change [] ∈ [[]] <;> simp
  | cons head tail ih =>
      obtain ⟨len,cyc⟩ := head
      have hHeadValid := hValid (len,cyc) (by simp)
      have hTailValid : eightTenComponentProfileValid tail := by
        intro c hc
        exact hValid c (by simp [hc])
      have hLenPositive : 0 < len := hHeadValid.1
      have hEq : len + eightTenComponentVertexCount tail = total := by
        simpa [eightTenComponentVertexCount] using hSize
      have hLenLe : len ≤ total := by omega
      have hTailSize : eightTenComponentVertexCount tail = total-len := by omega
      have hCycleMem : cyc ∈ eightTenCycleFlags len := by
        by_cases hFour : 4 ≤ len
        · simp [eightTenCycleFlags,hFour]
        · have hFalse : cyc = false := by
            cases cyc <;> simp_all
          simp [eightTenCycleFlags,hFour,hFalse]
      cases fuel with
      | zero => omega
      | succ fuel =>
        cases total with
        | zero => omega
        | succ total =>
          have hTailBound : total+1-len ≤ fuel := by omega
          have hTailMem := ih (fuel := fuel) (total := total+1-len) hTailSize hTailValid hTailBound
          change (len,cyc)::tail ∈ eightTenComponentProfilesFuel (fuel+1) (total+1)
          simp only [eightTenComponentProfilesFuel,List.mem_flatMap]
          refine ⟨len-1,List.mem_range.mpr ?_,?_⟩
          · omega
          refine ⟨cyc, by simpa [Nat.sub_add_cancel (by omega : 1 ≤ len)] using hCycleMem,?_⟩
          simp only [List.mem_map]
          have hLen : len-1+1 = len := Nat.sub_add_cancel (by omega : 1 ≤ len)
          exact ⟨tail, by simpa [hLen] using hTailMem, by simp [hLen]⟩

theorem eightTenComponentProfile_mem_profiles {n : Nat} {P : EightTenComponentProfile}
    (hSize : eightTenComponentVertexCount P = n)
    (hValid : eightTenComponentProfileValid P) :
    P ∈ eightTenComponentProfiles n := by
  exact eightTenComponentProfile_mem_profilesFuel hSize hValid (by omega)

def eightTenIndependent (P : EightTenComponentProfile) (S : Finset (Fin 8)) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, u ≠ v → eightTenComponentAdj P u v = false

def eightTenMaskHas (mask v : Nat) : Bool := Nat.testBit mask v

def eightTenComponentEdges (P : EightTenComponentProfile) : List (Nat × Nat) :=
  (List.range 8).flatMap fun u =>
    ((List.range 8).filter fun v => eightTenComponentAdjNat P u v).map fun v => (u,v)

def eightTenMaskIndependent (edges : List (Nat × Nat)) (mask : Nat) : Bool :=
  edges.all fun e =>
    !(eightTenMaskHas mask e.1 && eightTenMaskHas mask e.2)

def eightTenMaskSupport (edges : List (Nat × Nat)) (p mask : Nat) : Bool :=
  mask < 256 && !eightTenMaskHas mask p && eightTenMaskIndependent edges mask &&
    (edges.filter fun e => e.1 = p).all fun e =>
      eightTenMaskHas mask e.2

/-! The matching profile below is the cheap upper bound used by the eight-vertex
checker.  Deleting `p` leaves paths; pair consecutive vertices in each path. -/

def eightTenOrdinaryMatchingCount : EightTenComponentProfile → Nat
  | [] => 0
  | (len,cyc)::tail => (if cyc then (len+1)/2 else len/2) + eightTenOrdinaryMatchingCount tail

def eightTenMatchingCountFrom : Nat → Nat → EightTenComponentProfile → Nat
  | _, _, [] => 0
  | target, offset, (len,cyc)::tail =>
      if target = 0 then
        (if cyc then (len-1)/2 else offset/2 + (len-offset-1)/2) +
          eightTenOrdinaryMatchingCount tail
      else (if cyc then (len+1)/2 else len/2) +
          eightTenMatchingCountFrom (target-1) offset tail

/-- Number of disjoint adjacent pairs after deleting the specified profile vertex. -/
def eightTenMatchingCountAt (P : EightTenComponentProfile) (p : Nat) : Nat :=
  match eightTenComponentLocate P p with
  | none => 0
  | some pos => eightTenMatchingCountFrom pos.component pos.offset P

/-- Matching upper bound on an independent support in the seven remaining vertices. -/
def eightTenAlphaAt (P : EightTenComponentProfile) (p : Nat) : Nat :=
  7 - eightTenMatchingCountAt P p

def eightTenAlphaMaskSearch (P : EightTenComponentProfile) (p : Nat) : Nat :=
  let edges := eightTenComponentEdges P
  ((List.range 256).filter (eightTenMaskSupport edges p)).foldl
    (fun best mask => max best ((List.range 8).filter (eightTenMaskHas mask)).length) 0

/-- Degree of the profile vertex from its path/cycle component data. -/
def eightTenDegreeAt (P : EightTenComponentProfile) (p : Nat) : Nat :=
  match eightTenComponentLocate P p with
  | none => 0
  | some pos =>
      if pos.cycle then 2
      else if pos.length = 1 then 0
      else if pos.offset = 0 ∨ pos.offset + 1 = pos.length then 1
      else 2

def eightTenDeficitAt (P : EightTenComponentProfile) (p : Nat) : Nat :=
  max (2 - eightTenDegreeAt P p) (6 - eightTenAlphaAt P p)

def eightTenDeficitValues (P : EightTenComponentProfile) : List Nat :=
  (List.range 8).map (eightTenDeficitAt P)

def eightTenDeficitStats (P : EightTenComponentProfile) : Nat × Nat × Bool :=
  let values := eightTenDeficitValues P
  (values.sum, values.foldl max 0, values.all (fun d => decide (d ≤ 2)))

def eightTenDeficitSum (P : EightTenComponentProfile) : Nat :=
  (eightTenDeficitStats P).1

def eightTenDeficitMax (P : EightTenComponentProfile) : Nat :=
  (eightTenDeficitStats P).2.1

def eightTenNumericallyFeasible (P : EightTenComponentProfile) : Bool :=
  let stats := eightTenDeficitStats P
  stats.2.2 && decide (32 + stats.1 ≤ 45 - 2 * stats.2.1)

def eightTenAcceptedProfiles : List EightTenComponentProfile :=
  (eightTenComponentProfiles 8).filter fun P => eightTenNumericallyFeasible P

def eightTenP5ThreeIsolates : EightTenComponentProfile :=
  [(5,false),(1,false),(1,false),(1,false)]

def eightTenTwoP3TwoIsolates : EightTenComponentProfile :=
  [(3,false),(3,false),(1,false),(1,false)]

def eightTenC4FourIsolates : EightTenComponentProfile :=
  [(4,true),(1,false),(1,false),(1,false),(1,false)]

set_option maxRecDepth 1000000 in
set_option maxHeartbeats 20000000 in
theorem eightTenAcceptedProfiles_shapes (P : EightTenComponentProfile)
    (hP : P ∈ eightTenAcceptedProfiles) :
    P.Perm eightTenP5ThreeIsolates ∨ P.Perm eightTenTwoP3TwoIsolates ∨
      P.Perm eightTenC4FourIsolates := by
  revert P
  decide

theorem eightTenNumericalProfiles_are_three_shapes (P : EightTenComponentProfile)
    (hValid : eightTenComponentProfileValid P)
    (hSize : eightTenComponentVertexCount P = 8)
    (hFeasible : eightTenNumericallyFeasible P = true) :
    P.Perm eightTenP5ThreeIsolates ∨ P.Perm eightTenTwoP3TwoIsolates ∨
      P.Perm eightTenC4FourIsolates := by
  have hMem := eightTenComponentProfile_mem_profiles hSize hValid
  have hAccepted : P ∈ eightTenAcceptedProfiles := by
    simp [eightTenAcceptedProfiles,hMem,hFeasible]
  exact eightTenAcceptedProfiles_shapes P hAccepted

#print axioms eightTenComponentProfiles_valid
#print axioms eightTenComponentProfile_mem_profiles
#print axioms eightTenAcceptedProfiles_shapes
#print axioms eightTenNumericalProfiles_are_three_shapes

end Erdos151.Order67
