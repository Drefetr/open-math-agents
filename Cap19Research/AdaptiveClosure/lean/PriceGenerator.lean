import PriceChecker

namespace Erdos151.PriceCheck
open Erdos151.Cap19
open Erdos151.GeneralLower.PaidDeletion.DirectBand

/- The search phase supplies estimates. All successful estimates must
   pass the same column checks as externally supplied bounds. -/
def estimate (xs : List ℤ) : ℤ :=
  match xs with
  | [] => 0
  | x :: rest => rest.foldl max x

def allRows (p : Model) (live : Bool) : List CutRow :=
  (interval 0 p.C).flatMap (rows p live)

def idleEstimate (p : Model) (b : Bid) (s : ℕ) : ℤ :=
  estimate ((allRows p false).map (p.host b s))

def selectedValues (p : Model) (b : Bid) (m : ℤ) (pre : Bool) : List ℤ :=
  (allRows p true).flatMap fun x =>
    ((labels x).filter fun t =>
      if pre then decide (m ≤ p.height t.1 t.2)
      else decide (p.height t.1 t.2 ≤ m)).map fun t =>
        p.pick b m x pre t.1 t.2

def liveEstimate (p : Model) (b : Bid) (m : ℤ) : Live :=
  ⟨estimate ((allRows p true).map (p.stay b m)),
   estimate (selectedValues p b m true), estimate (selectedValues p b m false)⟩

def degreeEstimate (p : Model) (b : Bid) (k : ℕ) : Degree :=
  let ds := interval 0 p.C
  ⟨estimate (ds.map (p.line b k false)), estimate (ds.map (p.line b k true))⟩

def tryIdle (p : Model) (b : Bid) (s : ℕ) (v : ℤ) : Option (IdleCert p b s) :=
  if h : (interval 0 p.C).all (idleAt p b s v) = true then
    some ⟨v, fun z hz => List.all_eq_true.mp h z (in_interval (Nat.zero_le z) hz)⟩
  else none

def tryLive (p : Model) (b : Bid) (m : ℤ) (v : Live) : Option (LiveCert p b m) :=
  if h : (interval 0 p.C).all (liveAt p b m v) = true then
    some ⟨v, fun z hz => List.all_eq_true.mp h z (in_interval (Nat.zero_le z) hz)⟩
  else none

def tryDegree (p : Model) (b : Bid) (k : ℕ) (v : Degree) : Option (DegreeCert p b k) :=
  if h : degreeAt p b k v = true then some ⟨v,h⟩ else none

/- For computed estimates, construct the proofs directly. For external
   estimates use tryIdle, tryLive and tryDegree above. -/
private theorem foldMax_upper (xs : List ℤ) (v a : ℤ) (h : v ≤ a ∨ v ∈ xs) :
    v ≤ xs.foldl max a := by
  induction xs generalizing a with
  | nil => simpa using h
  | cons y ys ih =>
    rw [List.foldl_cons]
    apply ih
    rcases h with h | h
    · exact Or.inl (h.trans (le_max_left _ _))
    rcases List.mem_cons.mp h with eq | mem
    · exact Or.inl (le_trans (le_of_eq eq) (le_max_right _ _))
    · exact Or.inr mem

theorem estimate_upper {xs : List ℤ} {v : ℤ} (h : v ∈ xs) : v ≤ estimate xs := by
  cases xs with
  | nil => simp at h
  | cons a rest =>
    apply foldMax_upper rest v a
    rcases List.mem_cons.mp h with e | m
    · exact Or.inl (le_of_eq e)
    · exact Or.inr m

private theorem foldMax_le (xs : List ℤ) (a u : ℤ) (ha : a ≤ u)
    (h : ∀ x ∈ xs, x ≤ u) : xs.foldl max a ≤ u := by
  induction xs generalizing a with
  | nil => exact ha
  | cons y ys ih =>
    rw [List.foldl_cons]
    exact ih _ (max_le ha (h y (by simp))) (fun x hx => h x (by simp [hx]))

theorem estimate_le_iff {xs : List ℤ} (ne : xs ≠ []) (u : ℤ) :
    estimate xs ≤ u ↔ ∀ x ∈ xs, x ≤ u := by
  refine ⟨fun hu _ hx => le_trans (estimate_upper hx) hu, ?_⟩
  intro h
  cases xs with
  | nil => exact (ne rfl).elim
  | cons y ys =>
    exact foldMax_le ys y u (h y (by simp)) (fun x hx => h x (by simp [hx]))

private theorem map_upper {α : Type} {xs : List α} {x : α} (f : α → ℤ) (hx : x ∈ xs) :
    f x ≤ estimate (xs.map f) :=
  estimate_upper (List.mem_map.mpr ⟨x,hx,rfl⟩)

private theorem row_mem {p : Model} {t : Bool} {z : ℕ} {x : CutRow}
    (hz : z ≤ p.C) (hx : x ∈ rows p t z) : x ∈ allRows p t :=
  List.mem_flatMap.mpr ⟨z, in_interval (Nat.zero_le _) hz, hx⟩

def generatedIdle (p : Model) (b : Bid) (s : ℕ) : IdleCert p b s := by
  refine ⟨idleEstimate p b s, ?_⟩
  intro z hz
  unfold idleAt
  apply List.all_eq_true.mpr
  intro x hx
  exact decide_eq_true (map_upper (p.host b s) (row_mem hz hx))

def generatedDegree (p : Model) (b : Bid) (k : ℕ) : DegreeCert p b k := by
  refine ⟨degreeEstimate p b k, ?_⟩
  unfold degreeAt
  apply List.all_eq_true.mpr
  intro d hd
  exact Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true (map_upper (p.line b k false) hd),
     decide_eq_true (map_upper (p.line b k true) hd)⟩

private theorem selected_upper (p : Model) (b : Bid) (m : ℤ) (pre : Bool)
    {x : CutRow} {t : ℤ × ℤ} (hx : x ∈ allRows p true) (ht : t ∈ labels x)
    (ok : (if pre then decide (m ≤ p.height t.1 t.2)
           else decide (p.height t.1 t.2 ≤ m)) = true) :
    p.pick b m x pre t.1 t.2 ≤ estimate (selectedValues p b m pre) := by
  apply estimate_upper
  unfold selectedValues
  exact List.mem_flatMap.mpr ⟨x, hx,
    List.mem_map.mpr ⟨t, List.mem_filter.mpr ⟨ht,ok⟩, rfl⟩⟩

def generatedLive (p : Model) (b : Bid) (m : ℤ) : LiveCert p b m := by
  refine ⟨liveEstimate p b m, ?_⟩
  intro z hz
  unfold liveAt
  apply List.all_eq_true.mpr
  intro x hx
  have mem := row_mem hz hx
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true (map_upper (p.stay b m) mem), ?_⟩
  apply List.all_eq_true.mpr
  intro t ht
  unfold labelAt
  refine Bool.and_eq_true_iff.mpr ⟨decide_eq_true ?_, decide_eq_true ?_⟩
  · intro peak
    exact selected_upper p b m true mem ht (decide_eq_true peak)
  · intro peak
    exact selected_upper p b m false mem ht (decide_eq_true peak)

def book (p : Model) (b : Bid) : Book p where
  bid := b
  idle s := some (generatedIdle p b s)
  active m := some (generatedLive p b m)
  degree k := some (generatedDegree p b k)

def shift (v : ℕ) (delta : ℤ) : ℕ := ((v : ℤ) + delta).toNat

def changeCut (delta : ℤ) : List Slice → List (List Slice)
  | [] => []
  | j :: js =>
    let variants := [{ j with c := shift j.c delta }, { j with t := shift j.t delta },
      { j with cs := shift j.cs delta }, { j with ts := shift j.ts delta }]
    (variants.map fun v => v :: js) ++ ((changeCut delta js).map fun vs => j :: vs)

def changeBid (b : Bid) (delta : ℤ) : List Bid :=
  [{ b with u := b.u + delta }, { b with v := b.v + delta },
   { b with inactive := b.inactive + delta }, { b with z := shift b.z delta },
   { b with f := shift b.f delta }, { b with g := shift b.g delta },
   { b with h := shift b.h delta }, { b with root := shift b.root delta },
   { b with energy := shift b.energy delta }, { b with reserve := shift b.reserve delta }] ++
  ((changeCut delta b.cuts).map fun js => { b with cuts := js })

/- Keep the payment scale and cut levels fixed. Every move changes at
   most one coordinate. The original seed remains available. -/
def candidates (seeds : List Bid) (steps : List ℤ) : List Bid :=
  seeds ++ (seeds.flatMap fun b => steps.flatMap (changeBid b))

variable {p : Model}

abbrev Witness (p : Model) (s k : ℕ) (m : ℤ) :=
  { w : Bid × Bounds // p.Fits w.1 s k m w.2 }

def witness (s k : ℕ) (m : ℤ) (t : Book p) : Option (Witness p s k m) :=
  match t.idle s, t.active m, t.degree k with
  | some i, some a, some d =>
    if h : p.total (combine i a d) s k < p.target t.bid s k m then
      some ⟨(t.bid, combine i a d), fits_of_axes i a d h⟩
    else none
  | _, _, _ => none

def firstSuccess {α β : Type} (f : α → Option β) : List α → Option β
  | [] => none
  | x :: xs => match f x with
    | none => firstSuccess f xs
    | some y => some y

def generate (p : Model) (s k : ℕ) (m : ℤ) (seeds : List Bid) (steps : List ℤ) :
    Option (Witness p s k m) :=
  firstSuccess (fun b => witness s k m (book p b)) (candidates seeds steps)

def pricedBounds (p : Model) (b : Bid) (s k : ℕ) (m : ℤ) : Bounds :=
  combine (generatedIdle p b s) (generatedLive p b m) (generatedDegree p b k)

private theorem has_result {α β : Type} (xs : List α) (f : α → Option β) :
    (firstSuccess f xs).isSome = true ↔ ∃ x ∈ xs, (f x).isSome = true := by
  induction xs with
  | nil => simp [firstSuccess]
  | cons x xs ih =>
    cases h : f x <;> simp [firstSuccess, h, ih]

/-- Completeness is relative to the finite search and its computed bounds. -/
theorem generate_iff (p : Model) (s k : ℕ) (m : ℤ) (seeds : List Bid) (steps : List ℤ) :
    (generate p s k m seeds steps).isSome = true ↔
      ∃ b ∈ candidates seeds steps, p.total (pricedBounds p b s k m) s k < p.target b s k m := by
  rw [generate, has_result]
  apply exists_congr
  intro b
  apply and_congr_right'
  unfold pricedBounds
  by_cases h : p.total (combine (generatedIdle p b s) (generatedLive p b m)
      (generatedDegree p b k)) s k < p.target b s k m <;> simp [witness, book, h]

theorem covered_of_generator
    (gen : (s k : ℕ) → (m : ℤ) → Option (Witness p s k m))
    (h : ∀ s k, p.q + k ≤ s → s ≤ p.n → ∀ m, p.lo ≤ m → m ≤ p.hi →
      (gen s k m).isSome = true) : p.Covered := by
  intro s k hs hn m lo hi
  have ok := h s k hs hn m lo hi
  cases hg : gen s k m with
  | none => simp [hg] at ok
  | some w => exact ⟨w.val.1, w.val.2, w.property⟩

theorem generator_covers (seeds : List Bid) (steps : List ℤ)
    (h : ∀ s k, p.q + k ≤ s → s ≤ p.n → ∀ m, p.lo ≤ m → m ≤ p.hi →
      ∃ b ∈ candidates seeds steps, p.total (pricedBounds p b s k m) s k < p.target b s k m) :
    p.Covered := by
  apply covered_of_generator (fun s k m => generate p s k m seeds steps)
  intro s k hs hn m lo hi
  exact (generate_iff p s k m seeds steps).mpr (h s k hs hn m lo hi)

#print axioms estimate_le_iff
#print axioms generatedLive
#print axioms generate_iff
#print axioms generator_covers
end Erdos151.PriceCheck
