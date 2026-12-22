import Std

/-! A lightweight exhaustive cut search using finite domains and Boolean tests. -/

namespace Erdos151.Order67.ResidualTwelveTwentySeven

def sideAdj (rows : Array Nat) (i j : Nat) : Bool :=
  i != j && ((rows[i]?.getD 0).testBit j || (rows[j]?.getD 0).testBit i)

def packedCompatible (near : Array Nat) (common touching : Nat) (i j m other : Nat) : Bool :=
  if sideAdj near i j then (common / 2 ^ (m &&& other)) % 2 == 1
  else (touching / 2 ^ (m ||| other)) % 2 == 1

def rowDomains (options : Array (List Nat)) (widths : List Nat) : List (List Nat) :=
  widths.map fun width => options[width]?.getD []

def columnDegree (s d : Nat) (outside : Array Nat) (masks : Nat → Nat) (j : Nat) : Nat :=
  ((List.range s).filter (fun i => j != i && !sideAdj outside j i)).length +
    ((List.range d).filter fun i => (masks i).testBit j).length

def orderedPairs (n : Nat) : List (Nat × Nat) :=
  (List.range n).flatMap fun i => (List.range n).filterMap fun j =>
    if i < j then some (i, j) else none

def orderedTriples (n : Nat) : List (Nat × Nat × Nat) :=
  (orderedPairs n).flatMap fun (i, j) => (List.range n).filterMap fun k =>
    if j < k then some (i, j, k) else none

/-- Filter the physically impossible columns before a positive lookup. -/
def columnChecks (s d : Nat) (outside near : Array Nat) (masks : Nat → Nat) : Bool :=
  (List.range s).all (fun j => decide (d ≤ columnDegree s d outside masks j)) &&
    ((orderedTriples d).filter fun (i, j, k) => !sideAdj near i j && !sideAdj near i k && !sideAdj near j k).all
      fun (i, j, k) => (List.range s).all fun a =>
        (masks i).testBit a || (masks j).testBit a || (masks k).testBit a

structure MaskRoute where
  key : Nat
  row : Nat
  far : Nat
  near : Nat

def lookup (routes : Array MaskRoute) (key : Nat) : Nat → Nat → Nat → Option MaskRoute
  | 0, _, _ => none
  | fuel + 1, lo, hi =>
    if lo < hi then
      let mid := (lo + hi) / 2
      match routes[mid]? with
      | none => none
      | some route =>
        if route.key < key then lookup routes key fuel (mid + 1) hi
        else if key < route.key then lookup routes key fuel lo mid
        else some route
    else none

def lookupMaskRoute (routes : Array MaskRoute) (masks : List Nat) : Option MaskRoute :=
  let key := masks.foldl (fun key mask => 256 * key + mask) 0
  lookup routes key routes.size 0 routes.size

def imageIndex {k : Nat} (images : Array Nat) (i : Fin k) : Fin k :=
  ⟨images[i.val]?.getD 0 % k, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def readPermutedMask {s d : Nat} (pS : Fin s → Fin s) (pN : Fin d → Fin d)
    (masks : Nat → Nat) (i : Nat) : Nat :=
  if hi : i < d then
    (BitVec.ofBoolListLE (List.ofFn fun j : Fin s => (masks (pN ⟨i, hi⟩).val).testBit (pS j).val)).toNat
  else 0

/-- The numeric row check does not use any of the graph-side target witnesses. -/
def routeCheck (s d : Nat) (farPerms nearPerms : Array (Array Nat))
    (witnessMasks : Array (List Nat)) (routes : Array MaskRoute) (masks : List Nat) : Bool :=
  match lookupMaskRoute routes masks with
  | none => false
  | some route =>
    match witnessMasks[route.row]?, farPerms[route.far]?, nearPerms[route.near]? with
    | some target, some pS, some pN =>
      let reindexed := readPermutedMask (imageIndex (k := s) pS) (imageIndex (k := d) pN)
        (fun i => masks[i]?.getD 0)
      decide ((List.range d).map reindexed = target)
    | _, _, _ => false

def leaf (s d : Nat) (outside near : Array Nat)
    (farPerms nearPerms : Array (Array Nat)) (witnessMasks : Array (List Nat))
    (routes : Array MaskRoute) (masks : Nat → Nat) : Bool :=
  let rows := (List.range d).map masks
  !columnChecks s d outside near (fun i => rows[i]?.getD 0) ||
    routeCheck s d farPerms nearPerms witnessMasks routes rows

/-- Search the successive row domains while preserving the already assigned prefix. -/
def search (pair : Nat → Nat → Nat → Nat → Bool) (accept : (Nat → Nat) → Bool) :
    Nat → List (List Nat) → (Nat → Nat) → Bool
  | _, [], assigned => accept assigned
  | row, options :: remaining, assigned => options.all fun mask =>
    !(List.range row).all (fun i => pair i row (assigned i) mask) ||
      search pair accept (row + 1) remaining (fun i => if i = row then mask else assigned i)

/-- Segment a long kernel reduction by the first row without changing later domains. -/
theorem search_of_first_row_buckets {pair : Nat → Nat → Nat → Nat → Bool}
    {accept : (Nat → Nat) → Bool} {row : Nat} {options : List Nat} {remaining : List (List Nat)}
    {assigned : Nat → Nat} {buckets : List (List Nat)}
    (hCover : options.all (fun mask => buckets.any fun bucket => bucket.contains mask) = true)
    (hChecked : ∀ bucket ∈ buckets, search pair accept row (bucket :: remaining) assigned = true) :
    search pair accept row (options :: remaining) assigned = true := by
  unfold search
  apply List.all_eq_true.mpr
  intro mask hMask
  obtain ⟨bucket, hb, hIn⟩ := List.any_eq_true.mp (List.all_eq_true.mp hCover mask hMask)
  exact List.all_eq_true.mp (hChecked bucket hb) mask (List.contains_iff_mem.mp hIn)

/-- Any assignment meeting the supplied row and pair tests follows a checked branch. -/
theorem search_accepts_assignment (pair : Nat → Nat → Nat → Nat → Bool)
    (accept : (Nat → Nat) → Bool) (assignment : Nat → Nat) (count : Nat)
    (hPair : ∀ i j, i < j → j < count → pair i j (assignment i) (assignment j) = true)
    (hExt : ∀ assigned, (∀ i < count, assigned i = assignment i) → accept assigned = accept assignment)
    (row : Nat) (options : List (List Nat)) (assigned : Nat → Nat)
    (hCount : row + options.length = count)
    (hInput : ∀ j < options.length, assignment (row + j) ∈ options[j]?.getD [])
    (hPrefix : ∀ i < row, assigned i = assignment i)
    (hChecked : search pair accept row options assigned = true) : accept assignment = true := by
  induction options generalizing row assigned with
  | nil =>
    have hRow : row = count := by simpa using hCount
    subst row
    rw [search, hExt _ hPrefix] at hChecked
    exact hChecked
  | cons domain rest ih =>
    have hRow : row < count := by simp only [List.length_cons] at hCount; omega
    have hChosen : assignment row ∈ domain := by simpa using hInput 0 (by simp)
    have hEarlier : (List.range row).all (fun i => pair i row (assigned i) (assignment row)) = true := by
      apply List.all_eq_true.mpr
      intro i hi
      have hLt := List.mem_range.mp hi
      rw [hPrefix i hLt]
      exact hPair i row hLt hRow
    have hChoice := List.all_eq_true.mp hChecked (assignment row) hChosen
    simp only [hEarlier, Bool.not_true, Bool.false_or] at hChoice
    apply ih (row + 1) (fun i => if i = row then assignment row else assigned i) _ _ _ hChoice
    · simp only [List.length_cons] at hCount
      omega
    · intro j hj
      have hNext := hInput (j + 1) (by simp only [List.length_cons]; omega)
      simpa only [List.getElem?_cons_succ, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm] using hNext
    · intro i hi
      by_cases he : i = row
      · simp [he]
      · simp [he, hPrefix i (by omega)]

end Erdos151.Order67.ResidualTwelveTwentySeven
