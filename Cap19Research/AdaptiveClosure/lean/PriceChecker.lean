import PriceModel

namespace Erdos151.PriceCheck
open Erdos151.Cap19
open Erdos151.GeneralLower.PaidDeletion.DirectBand

structure Live where
  stay : ℤ
  pre : ℤ
  last : ℤ

structure Degree where
  d0 : ℤ
  d1 : ℤ

def idleAt (p : Model) (b : Bid) (s : ℕ) (v : ℤ) (z : ℕ) : Bool :=
  (rows p false z).all fun x => decide (p.host b s x ≤ v)

def labelAt (p : Model) (b : Bid) (m : ℤ) (v : Live) (x : CutRow) (t : ℤ × ℤ) : Bool :=
  decide (m ≤ p.height t.1 t.2 → p.pick b m x true t.1 t.2 ≤ v.pre) &&
  decide (p.height t.1 t.2 ≤ m → p.pick b m x false t.1 t.2 ≤ v.last)

def liveAt (p : Model) (b : Bid) (m : ℤ) (v : Live) (z : ℕ) : Bool :=
  (rows p true z).all fun x =>
    decide (p.stay b m x ≤ v.stay) && (labels x).all (labelAt p b m v x)

/-- Check the terminal bound only at the row's lowest eligible label.
    The non-strict preterminal test still includes the tie. -/
def shortLiveAt (p : Model) (b : Bid) (m : ℤ) (v : Live) (z : ℕ) : Bool :=
  (rows p true z).all fun x =>
    decide (p.stay b m x ≤ v.stay) &&
      (decide (p.height 0 x.h ≤ m → p.pick b m x false 0 x.h ≤ v.last) &&
       (labels x).all fun t =>
         decide (m ≤ p.height t.1 t.2 → p.pick b m x true t.1 t.2 ≤ v.pre))

theorem liveAt_of_short {p : Model} {b : Bid} {m : ℤ} {v : Live} {z : ℕ}
    (chk : shortLiveAt p b m v z = true) : liveAt p b m v z = true := by
  unfold shortLiveAt at chk
  unfold liveAt
  apply List.all_eq_true.mpr
  intro x hx
  obtain ⟨stay, rest⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp chk x hx)
  obtain ⟨last, pre⟩ := Bool.and_eq_true_iff.mp rest
  refine Bool.and_eq_true_iff.mpr ⟨stay, List.all_eq_true.mpr ?_⟩
  intro t ht
  unfold labelAt
  refine Bool.and_eq_true_iff.mpr ⟨List.all_eq_true.mp pre t ht, ?_⟩
  apply decide_eq_true
  intro peak
  obtain ⟨he,hB⟩ := label_bounds ht
  have ha : p.height 0 x.h ≤ m := by
    unfold Model.height at peak ⊢
    omega
  exact le_trans (p.last_le_anchor b m x he hB) ((of_decide_eq_true last) ha)

def degreeAt (p : Model) (b : Bid) (k : ℕ) (v : Degree) : Bool :=
  (interval 0 p.C).all fun d =>
    decide (p.line b k false d ≤ v.d0) && decide (p.line b k true d ≤ v.d1)

/- Each proof belongs to exactly one model, one bid and one axis index.
   The columns can be discharged in separate theorems. -/
structure IdleCert (p : Model) (b : Bid) (s : ℕ) where
  val : ℤ
  ok : ∀ z, z ≤ p.C → idleAt p b s val z = true

structure LiveCert (p : Model) (b : Bid) (m : ℤ) where
  val : Live
  ok : ∀ z, z ≤ p.C → liveAt p b m val z = true

structure DegreeCert (p : Model) (b : Bid) (k : ℕ) where
  val : Degree
  ok : degreeAt p b k val = true

variable {p : Model} {b : Bid} {s k : ℕ} {m : ℤ}

def combine (i : IdleCert p b s) (a : LiveCert p b m) (d : DegreeCert p b k) : Bounds :=
  ⟨a.val.stay, a.val.pre, a.val.last, i.val, d.val.d0, d.val.d1⟩

theorem fits_of_axes (i : IdleCert p b s) (a : LiveCert p b m) (d : DegreeCert p b k)
    (strict : p.total (combine i a d) s k < p.target b s k m) :
    p.Fits b s k m (combine i a d) := by
  have liveOK (x : CutRow) (v : p.valid x) (h : x.live = true) :
      p.stay b m x ≤ a.val.stay ∧ ∀ t ∈ labels x, labelAt p b m a.val x t = true := by
    obtain ⟨hz,mem⟩ := in_rows v h
    have chk := a.ok x.m hz
    unfold liveAt at chk
    have parts := Bool.and_eq_true_iff.mp (List.all_eq_true.mp chk x mem)
    exact ⟨of_decide_eq_true parts.1, List.all_eq_true.mp parts.2⟩
  have degOK (j : ℕ) (hj : j ≤ p.C) :
      p.line b k false j ≤ d.val.d0 ∧ p.line b k true j ≤ d.val.d1 := by
    have chk := d.ok
    unfold degreeAt at chk
    have parts := Bool.and_eq_true_iff.mp
      (List.all_eq_true.mp chk j (in_interval (Nat.zero_le j) hj))
    exact ⟨of_decide_eq_true parts.1, of_decide_eq_true parts.2⟩
  refine ⟨?_, fun x v h => (liveOK x v h).1, ?_, ?_,
    fun j hj => (degOK j hj).1, fun j hj => (degOK j hj).2, strict⟩
  · intro x v h
    obtain ⟨hz,mem⟩ := in_rows v h
    have chk := i.ok x.m hz
    unfold idleAt at chk
    exact of_decide_eq_true (List.all_eq_true.mp chk x mem)
  · intro x v h e B he hx lh ub peak
    have chk := (liveOK x v h).2 (e,B) (in_labels he hx lh ub)
    unfold labelAt at chk
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp chk).1) peak
  · intro x v h e B he hx lh ub peak
    have chk := (liveOK x v h).2 (e,B) (in_labels he hx lh ub)
    unfold labelAt at chk
    exact (of_decide_eq_true (Bool.and_eq_true_iff.mp chk).2) peak

/- Partial tables save the cost of proving unused indices. A missing entry
   can never discharge a cell, even if its multiplier would be zero. -/
structure Book (p : Model) where
  bid : Bid
  idle : (s : ℕ) → Option (IdleCert p bid s)
  active : (m : ℤ) → Option (LiveCert p bid m)
  degree : (k : ℕ) → Option (DegreeCert p bid k)

def lookupCert {α : Type} [DecidableEq α] {f : α → Type}
    (xs : List (Sigma f)) (i : α) : Option (f i) :=
  xs.findSome? fun entry =>
    if h : entry.1 = i then some (Eq.mp (congrArg f h) entry.2) else none

def wins (t : Book p) (s k : ℕ) (m : ℤ) : Bool :=
  match t.idle s, t.active m, t.degree k with
  | some i, some a, some d => decide (p.total (combine i a d) s k < p.target t.bid s k m)
  | _, _, _ => false

theorem wins_sound (t : Book p) (h : wins t s k m = true) :
    ∃ l : Bounds, p.Fits t.bid s k m l := by
  cases hi : t.idle s with
  | none => simp [wins, hi] at h
  | some i =>
    cases ha : t.active m with
    | none => simp [wins, hi, ha] at h
    | some a =>
      cases hd : t.degree k with
      | none => simp [wins, hi, ha, hd] at h
      | some d =>
        simp only [wins, hi, ha, hd] at h
        exact ⟨combine i a d, fits_of_axes i a d (of_decide_eq_true h)⟩

abbrev Pool (p : Model) := ℕ → ℕ → ℤ → List (Book p)

def peakRow (p : Model) (pool : Pool p) (s k : ℕ) : Bool :=
  (signed p.lo p.hi).all fun m =>
    (pool s k m).any fun t => wins t s k m

def checkSupport (p : Model) (pool : Pool p) (s : ℕ) : Bool :=
  (interval 0 (s-p.q)).all (peakRow p pool s)

def check (p : Model) (pool : Pool p) : Bool :=
  (interval p.q p.n).all (checkSupport p pool)

theorem sound_by_support (pool : Pool p)
    (h : ∀ s, p.q ≤ s → s ≤ p.n → checkSupport p pool s = true) : p.Covered := by
  intro s k hsk hs m lo hi
  have chk := h s (by omega) hs
  unfold checkSupport at chk
  have row := List.all_eq_true.mp chk k (in_interval (Nat.zero_le k) (by omega))
  unfold peakRow at row
  have cell := List.all_eq_true.mp row m (in_signed lo hi)
  obtain ⟨t,_,win⟩ := List.any_eq_true.mp cell
  exact ⟨t.bid, wins_sound t win⟩

theorem sound (pool : Pool p) (h : check p pool = true) : p.Covered := by
  unfold check at h
  exact sound_by_support pool fun s lo hi => List.all_eq_true.mp h s (in_interval lo hi)

/-- A separate selector is allowed for each (s,k). The proof checker
    itself still ranges over the whole peak interval. -/
def RowOK (p : Model) (s k : ℕ) : Prop :=
  ∃ pool : Pool p, peakRow p pool s k = true

theorem assembleRows (h : ∀ s, p.q ≤ s → s ≤ p.n →
    ∀ k, 0 ≤ k → k ≤ s-p.q → RowOK p s k) : p.Covered := by
  intro s k hsk hs m lo hi
  obtain ⟨pool,hp⟩ := h s (by omega) hs k (Nat.zero_le _) (by omega)
  unfold peakRow at hp
  obtain ⟨t,_,win⟩ := List.any_eq_true.mp (List.all_eq_true.mp hp m (in_signed lo hi))
  exact ⟨t.bid, wins_sound t win⟩

/-- Assemble finite families without relying on interval_cases. -/
theorem closedNext {P : ℕ → Prop} {l u : ℕ} (head : P l)
    (tail : ∀ i, l+1 ≤ i → i ≤ u → P i) : ∀ i, l ≤ i → i ≤ u → P i := by
  intro i lo hi
  by_cases e : l = i
  · exact e ▸ head
  · exact tail i (by omega) hi

theorem through19 (P : ℕ → Prop)
    (h0 : P 0)
    (h1 : P 1)
    (h2 : P 2)
    (h3 : P 3)
    (h4 : P 4)
    (h5 : P 5)
    (h6 : P 6)
    (h7 : P 7)
    (h8 : P 8)
    (h9 : P 9)
    (h10 : P 10)
    (h11 : P 11)
    (h12 : P 12)
    (h13 : P 13)
    (h14 : P 14)
    (h15 : P 15)
    (h16 : P 16)
    (h17 : P 17)
    (h18 : P 18)
    (h19 : P 19) :
    ∀ z, z ≤ 19 → P z := by
  have h : ∀ z, 0 ≤ z → z ≤ 19 → P z := by
    refine closedNext (P := P) (l := 0) (u := 19) h0 ?_
    refine closedNext (P := P) (l := 1) (u := 19) h1 ?_
    refine closedNext (P := P) (l := 2) (u := 19) h2 ?_
    refine closedNext (P := P) (l := 3) (u := 19) h3 ?_
    refine closedNext (P := P) (l := 4) (u := 19) h4 ?_
    refine closedNext (P := P) (l := 5) (u := 19) h5 ?_
    refine closedNext (P := P) (l := 6) (u := 19) h6 ?_
    refine closedNext (P := P) (l := 7) (u := 19) h7 ?_
    refine closedNext (P := P) (l := 8) (u := 19) h8 ?_
    refine closedNext (P := P) (l := 9) (u := 19) h9 ?_
    refine closedNext (P := P) (l := 10) (u := 19) h10 ?_
    refine closedNext (P := P) (l := 11) (u := 19) h11 ?_
    refine closedNext (P := P) (l := 12) (u := 19) h12 ?_
    refine closedNext (P := P) (l := 13) (u := 19) h13 ?_
    refine closedNext (P := P) (l := 14) (u := 19) h14 ?_
    refine closedNext (P := P) (l := 15) (u := 19) h15 ?_
    refine closedNext (P := P) (l := 16) (u := 19) h16 ?_
    refine closedNext (P := P) (l := 17) (u := 19) h17 ?_
    refine closedNext (P := P) (l := 18) (u := 19) h18 ?_
    refine closedNext (P := P) (l := 19) (u := 19) h19 ?_
    intro i lo hi
    omega
  exact fun z hz => h z (Nat.zero_le z) hz

#print axioms liveAt_of_short
#print axioms fits_of_axes
#print axioms sound
#print axioms assembleRows

end Erdos151.PriceCheck
