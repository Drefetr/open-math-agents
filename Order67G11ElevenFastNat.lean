import Order67G11TriplePairs
import Order67G11EightPairs
import Order67G11TenPairs
import Order67G11ElevenPairs

/-! Natural-number based rechecks of the pair tables. -/
namespace Erdos151.Order67.G11.FastNat
open Erdos151.Order67.G11
open Erdos151.Order67.G11.Pure
open Erdos151.Order67.G11.Triple

structure Entry where
  f : Bool
  j : Nat
  b : Nat
  t : Nat
  a : Nat
  D : Nat
  raw : Nat
  clip : Nat
  hP : Nat
  hN : Nat
  lP : Nat
  lN : Nat
  xP : Nat
  xN : Nat
  t4 : Bool
  pure10 : Bool
  within4 : Bool
  within3 : Bool
  hit3 : Bool
  rich12 : Bool

def entry (L : Band.System) (R : Rebate) (f : Bool) (j b t : Nat) : Entry :=
  let p := L.rates f j b t
  let q := p.q
  { f := f, j := j, b := b, t := t,
    a := Triple.refundAt R b t,
    D := upperD f j b,
    raw := q.raw, clip := q.clipped,
    hP := Int.toNat q.upperH, hN := Int.toNat (-q.upperH),
    lP := Int.toNat q.upperL, lN := Int.toNat (-q.upperL),
    xP := Int.toNat p.upperX, xN := Int.toNat (-p.upperX),
    t4 := decide (t = 4),
    pure10 := decide (pureRow f j b = true ∧ b = 10),
    within4 := decide (6 ≤ b ∧ b - t ≤ 4),
    within3 := decide (6 ≤ b ∧ b - t ≤ 3),
    hit3 := decide (f = true ∧ b = 5 ∧ j = 3 ∧ t = 3),
    rich12 := decide (12 ≤ b) }

def idxList : List (Bool × Nat × Nat × Nat) :=
  [false,true].flatMap fun f =>
    (List.range 14).flatMap fun b =>
      (List.range (b+1)).flatMap fun t =>
        (List.range (Band.slots f b + 1)).map fun j => (f,j,b,t)

def entriesFor (L : Band.System) (R : Rebate) : List Entry :=
  idxList.map fun (f,j,b,t) => entry L R f j b t

theorem mem_idxList (f : Bool) {j b t : Nat} (hb : b < 14) (ht : t ≤ b)
    (hj : j ≤ Band.slots f b) : (f,j,b,t) ∈ idxList := by
  simp only [idxList, List.mem_flatMap, List.mem_map, List.mem_range,
    List.mem_cons, List.not_mem_nil, or_false]
  refine ⟨f, ?_, b, hb, t, Nat.lt_succ_of_le ht, j, Nat.lt_succ_of_le hj, rfl⟩
  cases f <;> simp

theorem indexed_true_of (P : Bool → Nat → Nat → Nat → Bool)
    (h : ∀ f j b t, b < 14 → t ≤ b → j ≤ Band.slots f b → P f j b t = true) :
    Pure.indexed P = true := by
  simp only [Pure.indexed, List.all_eq_true]
  intro f hf b hb t ht j hj
  have hb' : b < 14 := List.mem_range.mp hb
  have ht' : t < b + 1 := List.mem_range.mp ht
  have hj' : j < Band.slots f b + 1 := List.mem_range.mp hj
  exact h f j b t hb' (by omega) (by omega)

def capDecide (L : Band.System) (R : Rebate) (rho : Nat) (e : Entry) : Bool :=
  decide (Band.heavyFee L e.b ≤ e.raw ∧ e.a ≤ R.cap ∧
    (e.b < 6 → R.cap ≤ e.clip) ∧
    (e.b ≤ 8 → pureRow e.f e.j e.b ≠ true → rho ≤ e.raw + e.clip))

def owedNat (L : Band.System) (f : Bool) (raw clip a b c u D : Nat) : Nat :=
  2 * (raw * (c-1) + clip * (c - u - (if b < 6 then 1 else 0))) +
    (if f then L.nu * (2*(c-1)) else 0) +
    2*a*(D-u)

def pricePos (e : Entry) (b : Nat) : Nat :=
  if 6 ≤ b then (if 11 ≤ b then e.xP else e.hP) else e.lP

def priceNeg (e : Entry) (b : Nat) : Nat :=
  if 6 ≤ b then (if 11 ≤ b then e.xN else e.hN) else e.lN

def pairWithExtra (L : Band.System) (e e' : Entry) (x : Nat) : Bool :=
  decide (owedNat L e.f e.raw e.clip e.a e.b e'.b e'.t e'.D +
    owedNat L e'.f e'.raw e'.clip e'.a e'.b e.b e.t e.D + x +
    priceNeg e e'.b + priceNeg e' e.b ≤ pricePos e e'.b + pricePos e' e.b)

def pairDecide (L : Band.System) (e e' : Entry) : Bool :=
  pairWithExtra L e e' 0

theorem pairWithExtra_symm (L : Band.System) (e e' : Entry) (x : Nat) :
    pairWithExtra L e e' x = pairWithExtra L e' e x := by
  unfold pairWithExtra
  have h1 : owedNat L e.f e.raw e.clip e.a e.b e'.b e'.t e'.D +
        owedNat L e'.f e'.raw e'.clip e'.a e'.b e.b e.t e.D + x +
        priceNeg e e'.b + priceNeg e' e.b =
      owedNat L e'.f e'.raw e'.clip e'.a e'.b e.b e.t e.D +
        owedNat L e.f e.raw e.clip e.a e.b e'.b e'.t e'.D + x +
        priceNeg e' e.b + priceNeg e e'.b := by omega
  have h2 : pricePos e e'.b + pricePos e' e.b =
      pricePos e' e.b + pricePos e e'.b := by omega
  rw [h1, h2]

theorem pairDecide_symm (L : Band.System) (e e' : Entry) :
    pairDecide L e e' = pairDecide L e' e :=
  pairWithExtra_symm L e e' 0

def allPairs (pair : Entry → Entry → Bool) : List Entry → Bool
  | [] => true
  | e :: es => (e :: es).all (pair e) && allPairs pair es

theorem allPairs_sound (pair : Entry → Entry → Bool)
    (hsym : ∀ e e', pair e e' = pair e' e) :
    ∀ (es : List Entry), allPairs pair es = true →
      ∀ e ∈ es, ∀ e' ∈ es, pair e e' = true := by
  intro es
  induction es with
  | nil => simp [allPairs]
  | cons x xs ih =>
      intro h e he e' he'
      simp only [allPairs, Bool.and_eq_true_iff] at h
      have hx : ∀ y ∈ x :: xs, pair x y = true := List.all_eq_true.mp h.1
      rcases List.mem_cons.mp he with heq | he
      · subst e
        exact hx e' he'
      · rcases List.mem_cons.mp he' with heq' | he'
        · subst e'
          rw [hsym]
          exact hx e (List.mem_cons_of_mem x he)
        · exact ih h.2 e he e' he'

theorem indexed_of_fast (L : Band.System) (R : Rebate)
    (cap : Entry → Bool) (pair : Entry → Entry → Bool)
    (hsym : ∀ e e', pair e e' = pair e' e)
    (es : List Entry) (hEs : es = entriesFor L R)
    (h : (es.all cap && allPairs pair es) = true) :
    Pure.indexed (fun f j b t =>
      cap (entry L R f j b t) &&
      Pure.indexed (fun g k c u =>
        pair (entry L R f j b t) (entry L R g k c u))) = true := by
  subst hEs
  rw [Bool.and_eq_true_iff] at h
  obtain ⟨hcap,hpair⟩ := h
  apply indexed_true_of
  intro f j b t hb ht hj
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mp hcap
    apply List.mem_map.mpr
    exact ⟨(f,j,b,t), mem_idxList f hb ht hj, rfl⟩
  · apply indexed_true_of
    intro g k c u hc hu hk
    have hm1 : entry L R f j b t ∈ entriesFor L R := by
      apply List.mem_map.mpr
      exact ⟨(f,j,b,t), mem_idxList f hb ht hj, rfl⟩
    have hm2 : entry L R g k c u ∈ entriesFor L R := by
      apply List.mem_map.mpr
      exact ⟨(g,k,c,u), mem_idxList g hc hu hk, rfl⟩
    exact allPairs_sound pair hsym (entriesFor L R) hpair _ hm1 _ hm2

theorem toNat_diff (z : Int) : (Int.toNat z : Int) - (Int.toNat (-z) : Int) = z := by
  by_cases h : 0 ≤ z
  · rw [Int.toNat_of_nonneg h]
    have h2 : -z ≤ 0 := by omega
    rw [Int.toNat_of_nonpos h2]
    omega
  · have h2 : 0 ≤ -z := by omega
    rw [Int.toNat_of_nonneg h2]
    have h3 : z ≤ 0 := by omega
    rw [Int.toNat_of_nonpos h3]
    omega

theorem price_eq_parts (p : Band.Rate) (b : Nat) :
    Band.price p b =
      ((if 6 ≤ b then (if 11 ≤ b then Int.toNat p.upperX else Int.toNat p.q.upperH)
        else Int.toNat p.q.upperL : Nat) : Int) -
      ((if 6 ≤ b then (if 11 ≤ b then Int.toNat (-p.upperX) else Int.toNat (-p.q.upperH))
        else Int.toNat (-p.q.upperL) : Nat) : Int) := by
  unfold Band.price mixedPaid
  by_cases h6 : 6 ≤ b
  · by_cases h11 : 11 ≤ b
    · simp only [h6,h11,if_true]
      have hx := toNat_diff p.upperX
      omega
    · simp only [h6,h11,if_true,if_false]
      have hh := toNat_diff p.q.upperH
      omega
  · have h11 : ¬ 11 ≤ b := by omega
    simp only [h6,h11,if_true,if_false]
    have hl := toNat_diff p.q.upperL
    omega

theorem owedNat_cast (L : Band.System) (f : Bool) (raw clip a b c u D : Nat) :
    (owedNat L f raw clip a b c u D : Int) =
    Int.ofNat (2 * (raw * (c-1) + clip * (c - u - (if b < 6 then 1 else 0)))) +
      (if f then (L.nu : Int) else 0) * Int.ofNat (2*(c-1)) +
      Int.ofNat (2*a*(D-u)) := by
  unfold owedNat
  cases f
  · simp only [Bool.false_eq_true, if_false, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul,
      Nat.cast_ofNat]
    ring
  · simp only [if_true, Int.ofNat_eq_natCast, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]

theorem price_entry_eq (L : Band.System) (R : Rebate) (f : Bool) (j b t c : Nat) :
    Band.price (L.rates f j b t) c =
      ((pricePos (entry L R f j b t) c : Nat) : Int) -
      ((priceNeg (entry L R f j b t) c : Nat) : Int) := by
  unfold pricePos priceNeg entry
  exact price_eq_parts (L.rates f j b t) c

theorem pair_extra_entry_eq (L : Band.System) (R : Rebate) (f : Bool) (j b t : Nat)
    (g : Bool) (k c u : Nat) (x : Nat) :
    pairWithExtra L (entry L R f j b t) (entry L R g k c u) x =
    decide (Pure.owed L f (L.rates f j b t) (Triple.refundAt R b t) b c u (upperD g k c) +
      Pure.owed L g (L.rates g k c u) (Triple.refundAt R c u) c b t (upperD f j b) +
      Int.ofNat x ≤
      Band.price (L.rates f j b t) c + Band.price (L.rates g k c u) b) := by
  unfold pairWithExtra
  rw [price_entry_eq L R f j b t c, price_entry_eq L R g k c u b]
  simp only [entry]
  unfold Pure.owed Band.rateOwed mixedOwed
  rw [← owedNat_cast L f (L.rates f j b t).q.raw (L.rates f j b t).q.clipped
        (Triple.refundAt R b t) b c u (upperD g k c),
      ← owedNat_cast L g (L.rates g k c u).q.raw (L.rates g k c u).q.clipped
        (Triple.refundAt R c u) c b t (upperD f j b)]
  apply decide_eq_decide.mpr
  rw [← Int.ofNat_le]
  push_cast
  simp only [Int.ofNat_eq_natCast]
  constructor <;> intro h <;> omega

theorem pair_entry_eq (L : Band.System) (R : Rebate) (f : Bool) (j b t : Nat)
    (g : Bool) (k c u : Nat) :
    pairDecide L (entry L R f j b t) (entry L R g k c u) =
    decide (Pure.owed L f (L.rates f j b t) (Triple.refundAt R b t) b c u (upperD g k c) +
      Pure.owed L g (L.rates g k c u) (Triple.refundAt R c u) c b t (upperD f j b) ≤
      Band.price (L.rates f j b t) c + Band.price (L.rates g k c u) b) := by
  unfold pairDecide
  simpa using pair_extra_entry_eq L R f j b t g k c u 0

def fastTripleCheck (L : Band.System) (R : Rebate) (rho : Nat)
    (es : List Entry) : Bool :=
  es.all (capDecide L R rho) && allPairs (pairDecide L) es

theorem triple_checkPairs_of_fast (L : Band.System) (R : Rebate) (rho : Nat)
    (es : List Entry) (hEs : es = entriesFor L R)
    (h : fastTripleCheck L R rho es = true) : Triple.checkPairs L R rho = true := by
  have hg := indexed_of_fast L R (capDecide L R rho) (pairDecide L)
    (pairDecide_symm L) es hEs h
  unfold Triple.checkPairs
  convert hg using 2
  funext f j b t
  dsimp only
  simp only [entry, capDecide]
  congr 2
  funext g k c u
  exact (pair_entry_eq L R f j b t g k c u).symm

def eightCapDecide (a h : Nat) (e : Entry) : Bool :=
  decide (pureRow e.f e.j e.b → e.b = 10 → (8 - e.t) * Eight.rate a h e.t ≤ e.clip)

def eightBillSrc (a h : Nat) (e : Entry) : Nat :=
  if e.pure10 then 2 * Eight.rate a h e.t else 0

def eightExtra (a h : Nat) (e e' : Entry) : Nat :=
  (if e'.within4 then eightBillSrc a h e else 0) +
  (if e.within4 then eightBillSrc a h e' else 0)

theorem eightExtra_symm (a h : Nat) (e e' : Entry) :
    eightExtra a h e e' = eightExtra a h e' e := by
  unfold eightExtra
  rw [Nat.add_comm]

def eightPairDecide (L : Band.System) (a h : Nat) (e e' : Entry) : Bool :=
  let extra := eightExtra a h e e'
  if extra = 0 then true else pairWithExtra L e e' extra

theorem eightPairDecide_symm (L : Band.System) (a h : Nat) (e e' : Entry) :
    eightPairDecide L a h e e' = eightPairDecide L a h e' e := by
  unfold eightPairDecide
  rw [eightExtra_symm]
  by_cases hx : eightExtra a h e' e = 0
  · simp [hx]
  · simp only [if_neg hx]
    exact pairWithExtra_symm L e e' _

theorem ite_conj4 (a b d e : Prop) [Decidable a] [Decidable b] [Decidable d] [Decidable e]
    (x : Nat) :
    (if d ∧ e then (if a ∧ b then x else 0) else 0) =
      (if a ∧ b ∧ d ∧ e then x else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hd : d <;> by_cases he : e <;>
    simp [ha, hb, hd, he]

theorem ite_conj5 (a b c d e : Prop) [Decidable a] [Decidable b] [Decidable c]
    [Decidable d] [Decidable e] (x : Nat) :
    (if d ∧ e then (if a ∧ b then (if c then x else 0) else 0) else 0) =
      (if a ∧ b ∧ c ∧ d ∧ e then x else 0) := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;>
    by_cases hd : d <;> by_cases he : e <;> simp [ha, hb, hc, hd, he]

theorem eightTerm_eq (L : Band.System) (R : Rebate) (a h : Nat)
    (f : Bool) (j b t : Nat) (g : Bool) (k c u : Nat) :
    (if (entry L R g k c u).within4 then eightBillSrc a h (entry L R f j b t) else 0)
      = Eight.bill a h f j b t c u := by
  unfold eightBillSrc Eight.bill
  simp only [entry, decide_eq_true_eq]
  exact ite_conj4 (pureRow f j b = true) (b = 10) (6 ≤ c) (c - u ≤ 4)
    (2 * Eight.rate a h t)

theorem eightExtra_entry_eq (L : Band.System) (R : Rebate) (a h : Nat)
    (f : Bool) (j b t : Nat) (g : Bool) (k c u : Nat) :
    eightExtra a h (entry L R f j b t) (entry L R g k c u) =
    Eight.bill a h f j b t c u + Eight.bill a h g k c u b t := by
  unfold eightExtra
  rw [eightTerm_eq L R a h f j b t g k c u,
      eightTerm_eq L R a h g k c u f j b t]

theorem eightPairDecide_entry_eq (L : Band.System) (R : Rebate) (a h : Nat)
    (f : Bool) (j b t : Nat) (g : Bool) (k c u : Nat) :
    eightPairDecide L a h (entry L R f j b t) (entry L R g k c u) =
    (let extra := Eight.bill a h f j b t c u + Eight.bill a h g k c u b t
     if extra = 0 then true else
       decide (Pure.owed L f (L.rates f j b t) (Triple.refundAt R b t) b c u (upperD g k c) +
         Pure.owed L g (L.rates g k c u) (Triple.refundAt R c u) c b t (upperD f j b) +
         Int.ofNat extra ≤
         Band.price (L.rates f j b t) c + Band.price (L.rates g k c u) b)) := by
  unfold eightPairDecide
  dsimp only
  rw [eightExtra_entry_eq]
  by_cases hx : Eight.bill a h f j b t c u + Eight.bill a h g k c u b t = 0
  · simp [hx]
  · simp only [if_neg hx]
    exact pair_extra_entry_eq L R f j b t g k c u _

def fastEightCheck (L : Band.System) (R : Rebate) (rho a h : Nat)
    (es : List Entry) : Bool :=
  fastTripleCheck L R rho es &&
    (es.all (eightCapDecide a h) && allPairs (eightPairDecide L a h) es)

theorem eight_checkPairs_of_fast (L : Band.System) (R : Rebate) (rho a h : Nat)
    (es : List Entry) (hEs : es = entriesFor L R)
    (ok : fastEightCheck L R rho a h es = true) : Eight.checkPairs L R rho a h = true := by
  unfold fastEightCheck at ok
  rw [Bool.and_eq_true_iff] at ok
  have htriple := triple_checkPairs_of_fast L R rho es hEs ok.1
  have hcustom := indexed_of_fast L R (eightCapDecide a h) (eightPairDecide L a h)
    (eightPairDecide_symm L a h) es hEs ok.2
  unfold Eight.checkPairs
  apply Bool.and_eq_true_iff.mpr
  refine ⟨htriple, ?_⟩
  convert hcustom using 2
  funext f j b t
  dsimp only
  simp only [entry, eightCapDecide]
  congr 2
  funext g k c u
  exact (eightPairDecide_entry_eq L R a h f j b t g k c u).symm

def tenCapDecide (s a h k6 : Nat) (e : Entry) : Bool :=
  decide (pureRow e.f e.j e.b → e.b = 10 →
    Ten.units s e.t * Ten.rate a h k6 e.t ≤ e.clip)

def tenBillSrc (s a h k6 : Nat) (e : Entry) : Nat :=
  if e.pure10 then
    if 0 < Ten.units s e.t then 2 * Ten.rate a h k6 e.t else 0
  else 0

def tenTargetOk (s : Nat) (e e' : Entry) : Bool :=
  if s == 1 && e.t4 then e'.within3 else e'.within4

def tenExtra (s a h k6 : Nat) (e e' : Entry) : Nat :=
  (if tenTargetOk s e e' then tenBillSrc s a h k6 e else 0) +
  (if tenTargetOk s e' e then tenBillSrc s a h k6 e' else 0)

theorem tenExtra_symm (s a h k6 : Nat) (e e' : Entry) :
    tenExtra s a h k6 e e' = tenExtra s a h k6 e' e := by
  unfold tenExtra
  rw [Nat.add_comm]

def tenPairDecide (L : Band.System) (s a h k6 : Nat) (e e' : Entry) : Bool :=
  let extra := tenExtra s a h k6 e e'
  if extra = 0 then true else pairWithExtra L e e' extra

theorem tenPairDecide_symm (L : Band.System) (s a h k6 : Nat) (e e' : Entry) :
    tenPairDecide L s a h k6 e e' = tenPairDecide L s a h k6 e' e := by
  unfold tenPairDecide
  rw [tenExtra_symm]
  by_cases hx : tenExtra s a h k6 e' e = 0
  · simp [hx]
  · simp only [if_neg hx]
    exact pairWithExtra_symm L e e' _

theorem tenTerm_eq (L : Band.System) (R : Rebate) (s a h k6 : Nat)
    (f : Bool) (j b t : Nat) (g : Bool) (k c u : Nat) :
    (if tenTargetOk s (entry L R f j b t) (entry L R g k c u)
      then tenBillSrc s a h k6 (entry L R f j b t) else 0)
      = Ten.bill s a h k6 f j b t c u := by
  unfold tenTargetOk tenBillSrc Ten.bill Ten.threshold
  simp only [entry, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq]
  by_cases hst : s = 1 ∧ t = 4
  · simp only [hst, if_true, true_and, and_true, decide_eq_true_eq]
    exact ite_conj5 (pureRow f j b = true) (b = 10) (0 < Ten.units 1 4)
      (6 ≤ c) (c - u ≤ 3) (2 * Ten.rate a h k6 4)
  · simp only [hst, if_false, decide_eq_true_eq]
    exact ite_conj5 (pureRow f j b = true) (b = 10) (0 < Ten.units s t)
      (6 ≤ c) (c - u ≤ 4) (2 * Ten.rate a h k6 t)

theorem tenExtra_entry_eq (L : Band.System) (R : Rebate) (s a h k6 : Nat)
    (f : Bool) (j b t : Nat) (g : Bool) (k c u : Nat) :
    tenExtra s a h k6 (entry L R f j b t) (entry L R g k c u) =
    Ten.bill s a h k6 f j b t c u + Ten.bill s a h k6 g k c u b t := by
  unfold tenExtra
  rw [tenTerm_eq L R s a h k6 f j b t g k c u,
      tenTerm_eq L R s a h k6 g k c u f j b t]

theorem tenPairDecide_entry_eq (L : Band.System) (R : Rebate) (s a h k6 : Nat)
    (f : Bool) (j b t : Nat) (g : Bool) (k c u : Nat) :
    tenPairDecide L s a h k6 (entry L R f j b t) (entry L R g k c u) =
    (let extra := Ten.bill s a h k6 f j b t c u + Ten.bill s a h k6 g k c u b t
     if extra = 0 then true else
       decide (Pure.owed L f (L.rates f j b t) (Triple.refundAt R b t) b c u (upperD g k c) +
         Pure.owed L g (L.rates g k c u) (Triple.refundAt R c u) c b t (upperD f j b) +
         Int.ofNat extra ≤
         Band.price (L.rates f j b t) c + Band.price (L.rates g k c u) b)) := by
  unfold tenPairDecide
  dsimp only
  rw [tenExtra_entry_eq]
  by_cases hx : Ten.bill s a h k6 f j b t c u + Ten.bill s a h k6 g k c u b t = 0
  · simp [hx]
  · simp only [if_neg hx]
    exact pair_extra_entry_eq L R f j b t g k c u _

def fastTenCheck (L : Band.System) (R : Rebate) (rho s a h k6 : Nat)
    (es : List Entry) : Bool :=
  fastTripleCheck L R rho es &&
    (es.all (tenCapDecide s a h k6) && allPairs (tenPairDecide L s a h k6) es)

theorem ten_checkPairs_of_fast (L : Band.System) (R : Rebate) (rho s a h k6 : Nat)
    (es : List Entry) (hEs : es = entriesFor L R)
    (ok : fastTenCheck L R rho s a h k6 es = true) : Ten.checkPairs L R rho s a h k6 = true := by
  unfold fastTenCheck at ok
  rw [Bool.and_eq_true_iff] at ok
  have htriple := triple_checkPairs_of_fast L R rho es hEs ok.1
  have hcustom := indexed_of_fast L R (tenCapDecide s a h k6) (tenPairDecide L s a h k6)
    (tenPairDecide_symm L s a h k6) es hEs ok.2
  unfold Ten.checkPairs
  apply Bool.and_eq_true_iff.mpr
  refine ⟨htriple, ?_⟩
  convert hcustom using 2
  funext f j b t
  dsimp only
  simp only [entry, tenCapDecide]
  congr 2
  funext g k c u
  exact (tenPairDecide_entry_eq L R s a h k6 f j b t g k c u).symm

def elevenSide (s a h k6 lim : Nat) (e e' : Entry) : Nat :=
  (if tenTargetOk s e e' then tenBillSrc s a h k6 e else 0) +
  (if e.hit3 && e'.rich12 then 2*lim else 0)

def elevenExtra (s a h k6 lim : Nat) (e e' : Entry) : Nat :=
  elevenSide s a h k6 lim e e' + elevenSide s a h k6 lim e' e

theorem elevenExtra_symm (s a h k6 lim : Nat) (e e' : Entry) :
    elevenExtra s a h k6 lim e e' = elevenExtra s a h k6 lim e' e := by
  unfold elevenExtra
  rw [Nat.add_comm]

def elevenPairDecide (L : Band.System) (s a h k6 lim : Nat) (e e' : Entry) : Bool :=
  let extra := elevenExtra s a h k6 lim e e'
  if extra = 0 then true else pairWithExtra L e e' extra

theorem elevenPairDecide_symm (L : Band.System) (s a h k6 lim : Nat) (e e' : Entry) :
    elevenPairDecide L s a h k6 lim e e' = elevenPairDecide L s a h k6 lim e' e := by
  unfold elevenPairDecide
  rw [elevenExtra_symm]
  by_cases hx : elevenExtra s a h k6 lim e' e = 0
  · simp only [if_pos hx]
  · simp only [if_neg hx]
    exact pairWithExtra_symm L e e' _

theorem elevenLimit_entry_eq (L : Band.System) (R : Rebate) (lim : Nat)
    (f : Bool) (j b t : Nat) (g : Bool) (k c u : Nat) :
    (if (entry L R f j b t).hit3 && (entry L R g k c u).rich12 then 2*lim else 0)
      = (if f = true ∧ b = 5 ∧ j = 3 ∧ t = 3 ∧ 12 ≤ c then 2*lim else 0) := by
  unfold entry
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases h : f = true ∧ b = 5 ∧ j = 3 ∧ t = 3 ∧ 12 ≤ c
  · have h' : (f = true ∧ b = 5 ∧ j = 3 ∧ t = 3) ∧ 12 ≤ c := by tauto
    simp [h, h']
  · have h' : ¬ ((f = true ∧ b = 5 ∧ j = 3 ∧ t = 3) ∧ 12 ≤ c) := by tauto
    simp [h, h']

theorem elevenBill_eq_ten (s a h k6 lim : Nat)
    (f : Bool) (j b t c u : Nat) :
    Eleven.bill s a h k6 lim f j b t c u =
    Ten.bill s a h k6 f j b t c u +
      (if f = true ∧ b = 5 ∧ j = 3 ∧ t = 3 ∧ 12 ≤ c then 2*lim else 0) := by
  unfold Eleven.bill Ten.bill
  rfl

theorem elevenTerm_eq (L : Band.System) (R : Rebate) (s a h k6 lim : Nat)
    (f : Bool) (j b t : Nat) (g : Bool) (k c u : Nat) :
    elevenSide s a h k6 lim (entry L R f j b t) (entry L R g k c u)
      = Eleven.bill s a h k6 lim f j b t c u := by
  unfold elevenSide
  rw [tenTerm_eq L R s a h k6 f j b t g k c u]
  rw [elevenBill_eq_ten s a h k6 lim f j b t c u]
  rw [elevenLimit_entry_eq L R lim f j b t g k c u]

theorem elevenExtra_entry_eq (L : Band.System) (R : Rebate) (s a h k6 lim : Nat)
    (f : Bool) (j b t : Nat) (g : Bool) (k c u : Nat) :
    elevenExtra s a h k6 lim (entry L R f j b t) (entry L R g k c u) =
    Eleven.bill s a h k6 lim f j b t c u + Eleven.bill s a h k6 lim g k c u b t := by
  unfold elevenExtra
  rw [elevenTerm_eq L R s a h k6 lim f j b t g k c u,
      elevenTerm_eq L R s a h k6 lim g k c u f j b t]

theorem elevenPairDecide_entry_eq (L : Band.System) (R : Rebate) (s a h k6 lim : Nat)
    (f : Bool) (j b t : Nat) (g : Bool) (k c u : Nat) :
    elevenPairDecide L s a h k6 lim (entry L R f j b t) (entry L R g k c u) =
    (let extra := Eleven.bill s a h k6 lim f j b t c u +
        Eleven.bill s a h k6 lim g k c u b t
     if extra = 0 then true else
       decide (Pure.owed L f (L.rates f j b t) (Triple.refundAt R b t) b c u (upperD g k c) +
         Pure.owed L g (L.rates g k c u) (Triple.refundAt R c u) c b t (upperD f j b) +
         Int.ofNat extra ≤
         Band.price (L.rates f j b t) c + Band.price (L.rates g k c u) b)) := by
  unfold elevenPairDecide
  dsimp only
  rw [elevenExtra_entry_eq]
  by_cases hx : Eleven.bill s a h k6 lim f j b t c u +
      Eleven.bill s a h k6 lim g k c u b t = 0
  · simp only [hx, if_true]
  · simp only [if_neg hx]
    exact pair_extra_entry_eq L R f j b t g k c u _

def fastElevenCheck (L : Band.System) (R : Rebate) (rho s a h k6 lim : Nat)
    (es : List Entry) : Bool :=
  fastTripleCheck L R rho es &&
    (es.all (tenCapDecide s a h k6) && allPairs (elevenPairDecide L s a h k6 lim) es)

theorem eleven_checkPairs_of_fast (L : Band.System) (R : Rebate) (rho s a h k6 lim : Nat)
    (es : List Entry) (hEs : es = entriesFor L R)
    (ok : fastElevenCheck L R rho s a h k6 lim es = true) :
    Eleven.checkPairs L R rho s a h k6 lim = true := by
  unfold fastElevenCheck at ok
  rw [Bool.and_eq_true_iff] at ok
  have htriple := triple_checkPairs_of_fast L R rho es hEs ok.1
  have hcustom := indexed_of_fast L R (tenCapDecide s a h k6) (elevenPairDecide L s a h k6 lim)
    (elevenPairDecide_symm L s a h k6 lim) es hEs ok.2
  unfold Eleven.checkPairs
  apply Bool.and_eq_true_iff.mpr
  refine ⟨htriple, ?_⟩
  convert hcustom using 2
  funext f j b t
  dsimp only
  simp only [entry, tenCapDecide]
  congr 2
  funext g k c u
  exact (elevenPairDecide_entry_eq L R s a h k6 lim f j b t g k c u).symm

end Erdos151.Order67.G11.FastNat
