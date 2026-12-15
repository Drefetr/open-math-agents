import Order67G11BandCheck
import Order67G11SharpScan

/-! The finite bound with additional contact terms for large bare degrees
and for the support of one fixed critical subgraph. -/
namespace Erdos151.Order67.G11.Band
open G12 Generalisation12.Luna

def changeAt (L : System) (p : Rate) (b r : Nat) : Int :=
  (r : Int)*(p.upperX - p.q.upperH) +
    L.mu*(2*(r : Int)*(1-(r : Int)) - (if 11 ≤ b then 4*(r : Int) else 0))

def coverChange (L : System) (p : Rate) (b t : Nat) : Int :=
  ((List.range (t+1)).map (changeAt L p b)).foldl max 0

private theorem max_ge (xs : List Int) (y x : Int) (h : x ∈ xs ∨ x ≤ y) :
    x ≤ xs.foldl max y := by
  induction xs generalizing y with
  | nil => simpa using h
  | cons a l ih =>
    apply ih
    simp only [List.mem_cons] at h
    rcases h with (rfl|hx)|hx
    · exact Or.inr (Int.le_max_right _ _)
    · exact Or.inl hx
    · exact Or.inr (Int.le_trans hx (Int.le_max_left _ _))

theorem changeAt_le (L : System) (p : Rate) (b : Nat) {r t : Nat} (h : r ≤ t) :
    changeAt L p b r ≤ coverChange L p b t :=
  max_ge _ _ _ (Or.inl (List.mem_map.mpr ⟨r,List.mem_range.mpr (Nat.lt_succ_of_le h),rfl⟩))

def adjustment (L : System) (f : Bool) (d b t ell : Nat) : Int :=
  let h := d-b
  let p := L.atRoot f d b t
  Int.ofNat (if f then (h-8)*p.extra else 0) + coverChange L p b t +
    (if f then (L.nu : Int)*(Int.ofNat (8*(2*b+h-8)+22*(h-8)) - ell) else 0)

def rootCharge (L : System) (K : Nat) (f : Bool) (d b t ell : Nat) : Int :=
  rootQuote (L.atRoot f d b t).q K d b t ell + adjustment L f d b t ell

def globalCost (L : System) (x r : Nat) : Int :=
  (L.mu : Int)*(4*(x : Int)*((x : Int)-1)) + (L.nu : Int)*(4*(r : Int)*((r : Int)-9) - 50)

structure Certificate where
  L : System
  deletion : Nat
  balance : Int
  theta : Int
  core : Int
  low : Int
  high : Int

def population (T : Certificate) (K x r : Nat) : Int :=
  67*T.low + (K : Int)*(T.high-T.low) + globalCost T.L x r -
    (x : Int)*T.theta - (r : Int)*T.core

def score (T : Certificate) (K : Nat) (p : Nat → Nat → Table) (f : Bool)
    (d b k t m y : Nat) : Int :=
  let h := d-b
  let M := fullLow h k m
  let ell := strongContactFloorAt 67 13 d b
  let floor := (p b t).price (66-d+k)
  T.deletion * deletionTerm 67 d h k (tailBound h k) y 33 floor +
    T.balance * ((k : Int)-y) +
    rootCharge T.L K f d b t ell +
    Int.ofNat (mixedCost (T.L.prices f) d b k M t)

def localBound (T : Certificate) (f : Bool) (b : Nat) : Int :=
  (if 6 ≤ b then T.high else T.low) - (if 11 ≤ b then T.theta else 0) -
    (if f then T.core else 0)

def checkCase (T : Certificate) (K : Nat) (p : Nat → Nat → Table)
    (d b k t m y : Nat) : Bool :=
  decide (score T K p false d b k t m y ≤ localBound T false b ∧
    (8 ≤ d-b ∧ 4 ≤ d-b-k → score T K p true d b k t m y ≤ localBound T true b))

def checkProfile (T : Certificate) (K : Nat) (p : Nat → Nat → Table)
    (d b k t : Nat) : Bool :=
  if (K-17 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59) ∧
      strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t then
    match linkProfile (d-b) k with
    | none => true
    | some (m,_) => (List.range (d-b+1)).all (checkCase T K p d b k t m)
  else true

def scan (T : Certificate) (K : Nat) (p : Nat → Nat → Table) : Bool :=
  (List.range 14).all fun d =>
    (List.range (d+1)).all fun b =>
      (List.range (d-b+1)).all fun k =>
        (List.range (b+1)).all fun t => checkProfile T K p d b k t

structure Valid (T : Certificate) (K : Nat) (p : Nat → Nat → Table) : Prop where
  pairsOk : pairs T.L = true
  marksOk : marks T.L = true
  steps : ∀ f, mixedSteps (T.L.prices f) = true
  casesOk : scan T K p = true

theorem Valid.score_le {T : Certificate} {K : Nat} {p : Nat → Nat → Table}
    (ok : Valid T K p) {d b k t m w y : Nat} (hd : d ≤ 13) (hb : b ≤ d)
    (hk : k ≤ d-b) (ht : t ≤ b) (hy : y ≤ d-b)
    (hq : K-17 ≤ t+(if 6 ≤ b then 1 else 0) → 66-d+k ≤ 59)
    (prof : linkProfile (d-b) k = some (m,w))
    (cost : strongContactFloorAt 67 13 d b ≤ stageUpper 13 d b t)
    (f : Bool) (cut : f = true → 8 ≤ d-b ∧ 4 ≤ d-b-k) :
    score T K p f d b k t m y ≤ localBound T f b := by
  have h := checked_entry (checked_entry (checked_entry (checked_entry ok.casesOk hd) hb) hk) ht
  simp only [checkProfile,if_pos (And.intro hq cost),prof] at h
  have atY := checked_entry h hy
  simp only [checkCase,decide_eq_true_eq] at atY
  cases f
  · exact atY.1
  · exact atY.2 (cut rfl)

#print axioms Valid.score_le
end Erdos151.Order67.G11.Band
