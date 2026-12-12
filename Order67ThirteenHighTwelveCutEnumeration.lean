import Order67ThirteenHighTwelvePackedCut

/-! Enumerate monotone row lists subject to the initial leaf, degree and shortage bounds. -/
namespace Erdos151.Order67.RankTwelveSupport
open RankTwelveWord

def rowWeight (z : Nat) : Nat :=
  let d := pop13 z
  if d ≥ 4 then 2 else if d ≥ 2 then 1 else 0

def isLeafRow (z : Nat) : Bool := pop13 z == 1

def maskAllowed (r core v : Nat) : Bool :=
  decide (pop13 v ≤ 4) &&
    !anyBelow (fun j => v.testBit j && decide ((packedMask core j &&& v) ≠ 0)) r

def columnCount (rows : List Nat) (j : Nat) : Nat := rows.countP (fun v => v.testBit j)

def columnShortage (r : Nat) (rows : List Nat) : Nat :=
  sumBelow (fun j => 2-columnCount rows j) r

def tenCore (r core : Nat) (rows : List Nat) : Bool :=
  anyBelow (fun j => decide (5 ≤ pop13 (packedMask core j) + columnCount rows j)) r

def packMasks : List Nat → Nat
  | [] => 0
  | v :: vs => v + 32*packMasks vs

def terminalCheck (r core : Nat) (found : Nat → Bool) (rows : List Nat) (budget leaves : Nat) : Bool :=
  if 4 ≤ leaves ∧ columnShortage r rows ≤ budget ∧ tenCore r core rows = true
  then found (packMasks rows) else true

def checkRows (r core : Nat) (found : Nat → Bool) : Nat → Nat → Nat → Nat → List Nat → Bool
  | 0, _, budget, leaves, rev => terminalCheck r core found rev.reverse budget leaves
  | k+1, first, budget, leaves, rev =>
    if leaves+(k+1) < 4 then true else
    (List.range (2^r-first)).all (fun h =>
      let v := first+h
      if maskAllowed r core v && decide (rowWeight v ≤ budget)
      then checkRows r core found k v (budget-rowWeight v) (leaves + (if isLeafRow v then 1 else 0)) (v::rev)
      else true)

def coreCovers (r core : Nat) (found : Nat → Bool) : Bool := checkRows r core found (13-r) 0 2 0 []

def CandidateRows (r core : Nat) (rows : List Nat) : Prop :=
  rows.length = 13-r ∧ rows.Pairwise (· ≤ ·) ∧
  (∀ v ∈ rows, v < 2^r ∧ maskAllowed r core v = true) ∧
  4 ≤ rows.countP isLeafRow ∧ (rows.map rowWeight).sum + columnShortage r rows ≤ 2 ∧
  tenCore r core rows = true

theorem checkRows_covers (r core : Nat) (found : Nat → Bool) (rows : List Nat)
    (first budget leaves : Nat) (rev : List Nat)
    (hOrder : rows.Pairwise (· ≤ ·)) (hFirst : ∀ v ∈ rows, first ≤ v)
    (hValid : ∀ v ∈ rows, v < 2^r ∧ maskAllowed r core v = true)
    (hLeaves : 4 ≤ leaves + rows.countP isLeafRow)
    (hCost : (rows.map rowWeight).sum + columnShortage r (rev.reverse++rows) ≤ budget)
    (hTen : tenCore r core (rev.reverse++rows) = true)
    (hCheck : checkRows r core found rows.length first budget leaves rev = true) :
    found (packMasks (rev.reverse++rows)) = true := by
  induction rows generalizing first budget leaves rev with
  | nil =>
    simp only [List.countP_nil,Nat.add_zero] at hLeaves
    simp only [List.map_nil,List.sum_nil,Nat.zero_add,List.append_nil] at hCost
    simp only [List.append_nil] at hTen ⊢
    simpa [checkRows,terminalCheck,hLeaves,hCost,hTen] using hCheck
  | cons z zs ih =>
    obtain ⟨hzNext,hTail⟩ := List.pairwise_cons.mp hOrder
    obtain ⟨hzBound,hzOK⟩ := hValid z (by simp)
    have hzFirst := hFirst z (by simp)
    have hzCost : rowWeight z ≤ budget := by simp only [List.map_cons,List.sum_cons] at hCost; omega
    have hLen := List.countP_le_length (p := isLeafRow) (l := z::zs)
    have hEnough : ¬leaves+(zs.length+1) < 4 := by simp only [List.length_cons] at hLen; omega
    simp only [List.length_cons,checkRows,if_neg hEnough] at hCheck
    have hOff : z-first < 2^r-first := by omega
    have hNext := List.all_eq_true.mp hCheck (z-first) (List.mem_range.mpr hOff)
    have hEq : first+(z-first) = z := by omega
    simp only [hEq,hzOK,decide_eq_true hzCost,Bool.and_self,ite_true] at hNext
    have hAll : (z::rev).reverse++zs = rev.reverse++z::zs := by simp
    rw [← hAll]
    apply ih z (budget-rowWeight z) (leaves+(if isLeafRow z then 1 else 0)) (z::rev) hTail hzNext
      (fun v hv => hValid v (by simp [hv])) _ _ (hAll ▸ hTen) hNext
    · simp only [List.countP_cons] at hLeaves
      omega
    · rw [hAll]
      simp only [List.map_cons,List.sum_cons] at hCost
      omega

theorem coreCovers_sound {r core : Nat} {found : Nat → Bool} (h : coreCovers r core found = true)
    {rows : List Nat} (hv : CandidateRows r core rows) : found (packMasks rows) = true := by
  obtain ⟨hLen,hOrder,hValid,hLeaf,hCost,hTen⟩ := hv
  apply checkRows_covers r core found rows 0 2 0 [] hOrder (fun _ _ => Nat.zero_le _) hValid
    (by simpa using hLeaf) (by simpa using hCost) (by simpa using hTen)
  rwa [hLen]

#print axioms coreCovers_sound
end Erdos151.Order67.RankTwelveSupport
