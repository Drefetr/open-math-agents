import TrioTable173
import NestedRegions

/-! Evaluate all 37 strict margins at once. Each successful lane must
    also have verified host, peak and terminal bounds for this direction. -/
namespace Erdos151.Cap21.Nested.Trio
open Erdos151.PriceCheck Erdos151.Cap21.Replay Word

def column (w : ℤ) : V 37 (readAt w) where
  raw := w
  r := 10000000000
  ok := (List.range 37).all fun i => decide (digit w i ≤ 20000000000)
  spec := by
    intro h i hi
    have := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    have := (digit_range w i).1
    unfold readAt
    omega

def Table.constant (a : Table) (s k : ℕ) : ℤ :=
  (a.dir.dir.b.reserve:ℤ)*19 - 24*(s:ℤ)*a.dir.dir.b.f + (a.dir.dir.rate:ℤ)*(40*(173-s:ℕ)) - (a.dir.dir.counter:ℤ)*((s-20-k)/11:ℕ) + extra a.dir s - ((173-s:ℕ):ℤ)*readAt a.off s -
    2*((173-s:ℕ):ℤ)*readAt a.idle k - 2*((s-(k+1):ℕ):ℤ)*readAt a.shift k - 1

def Table.margins (a : Table) (s k : ℕ) :=
  let v := (V.scale (base179 k) (column a.K)).sub (V.scale (discount179 s k) (column a.J))
  let v := v.add (V.const _ (a.constant s k))
  ((v.sub (V.mul (s-(k+1)) (column a.stay))).sub (V.mul k (column a.pre))).sub (column a.last)

def Table.hits (a : Table) (s k : ℕ) :=
  let v := a.margins s k
  if has a.support s && has a.deletions k && v.ok && decide (v.r < H) &&
      (List.range 37).all (fun i => decide (digit a.mask i ≤ 1))
  then band 37 a.mask v.sign else 0

theorem Table.hit {a : Table} {d : Inputs} {p : Permit} (v : a.Valid d p) {s k i : ℕ}
    (hs : s ≤ 173) (hk : 20+k ≤ s) (hi : i < 37)
    (hit : digit (a.hits s k) i ≠ 0) : Fits a.dir s k ((i:ℤ)+3) (a.bounds s k i) := by
  unfold hits at hit
  dsimp only at hit
  split at hit
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨off,deg⟩,ok⟩,hr⟩,mask⟩ := h
    have le := of_decide_eq_true (List.all_eq_true.mp mask i (List.mem_range.mpr hi))
    rw [band_digit _ _ hi,V.sign_digit _ ok hr hi] at hit
    have used : digit a.mask i = 1 := by
      by_contra bad
      rw [show digit a.mask i = 0 by have := (digit_range a.mask i).1; omega] at hit
      simp at hit
    refine a.sound v hs hk hi off deg used ?_
    split at hit
    · rename_i pos
      simp only [Table.constant,total,bounds] at pos ⊢
      rw [mul_comm (readAt a.K i),mul_comm (readAt a.J i)]
      omega
    · simp at hit
  · simp [digit] at hit

def union (x y : ℤ) : ℤ := (bits 37 x ||| bits 37 y : ℕ)

private theorem union_digit (x y : ℤ) {i : ℕ} (hi : i < 37) :
    digit (union x y) i = ((digit x i).toNat ||| (digit y i).toNat : ℕ) := by
  rw [← bits_digit x hi, ← bits_digit y hi, Int.toNat_natCast, Int.toNat_natCast,
    ← Nat.or_mod_two_pow, ← Nat.or_div_two_pow, Int.natCast_emod,
    Int.natCast_ediv,pow_mul,Int.natCast_pow]
  rfl

abbrev Selector := ℕ → Table
def Certified (f : Selector) : Prop := ∀ j, ∃ d p, (f j).Valid d p

def common (r : Region) : Bool :=
  decide (r.s = 0 ∧ r.k = 0 ∧ r.q = 21 ∧ r.bot = 0 ∧ r.top = 173 ∧ r.lo = 0 ∧ r.hi = 4096)

theorem matches_common {t : State} {s k : ℕ} (hs : s ≤ 173) (v : Possible s k t)
    {r : Region} (ok : common r) : r.matches s k t := by
  obtain ⟨a,b,c,d,e,f,g⟩ := of_decide_eq_true ok
  have low := v.low
  unfold base179 at low
  have h := v.high
  have q := v.qd.trans v.d21
  have u := v.u173
  have top := mul_le_mul_of_nonneg_left (show (t.q:ℤ)-8 ≤ 13 by omega) (Int.natCast_nonneg s)
  unfold Region.matches
  omega

def collect (f : Selector) (s k : ℕ) : List ℕ → ℤ
  | [] => 0
  | j::js => union (if common (f j).dir.window then (f j).hits s k else 0) (collect f s k js)


abbrev Plan := List ℕ × List (ℕ × List ℕ)

def windows (f : Selector) (s k i : ℕ) (r : Plan) : List Region :=
  ((r.2.flatMap fun z => if z.1 = i then z.2 else []).filter
    fun j => decide (digit ((f j).hits s k) i ≠ 0)).map fun j => (f j).dir.window

def success (f : Selector) (s k : ℕ) (r : Plan) :=
  let w := collect f s k r.1
  decide (w = ones 37) || (List.range 37).all fun i =>
    decide (digit w i ≠ 0) || testRegions s k (windows f s k i r)

theorem row {f : Selector} {s k : ℕ} (r : Plan) (hs : s ≤ 173) (hk : 20+k ≤ s)
    (ok : success f s k r) (cert : Certified f) : Row s k := by
  intro m lo hi t v
  let i := (m-3).toNat
  have h : i < 37 := by unfold i; omega
  have use (ls : List ℕ) (hit : digit (collect f s k ls) i ≠ 0) :
      ∃ (a : Offer) (l : Erdos151.Cap19.Bounds), a.window.matches s k t ∧ Fits a s k ((i:ℤ)+3) l := by
    induction ls with
    | nil => simp [collect,digit] at hit
    | cons j js ih =>
      rw [collect,union_digit _ _ h] at hit
      by_cases e : digit ((f j).hits s k) i = 0
      · refine ih fun z => ?_
        rw [z] at hit
        split at hit
        · simp [e] at hit
        · simp [digit] at hit
      by_cases g : common (f j).dir.window
      · obtain ⟨d,p,b⟩ := cert j
        exact ⟨_,_,matches_common hs v g,Table.hit b hs hk h e⟩
      refine ih fun z => ?_
      rw [if_neg g,z] at hit
      simp [digit] at hit
  rw [show m = (i:ℤ)+3 by unfold i; omega]
  simp only [success,Bool.or_eq_true,decide_eq_true_eq] at ok
  rcases ok with ok|ok
  · exact use _ (by rw [ok,one_digit h];decide)
  have b := List.all_eq_true.mp ok i (List.mem_range.mpr h)
  simp only [Bool.or_eq_true,decide_eq_true_eq] at b
  rcases b with b|b
  · exact use _ b
  obtain ⟨w,hw,mw⟩ := region_sound v b
  obtain ⟨j,jm,rfl⟩ := List.mem_map.mp hw
  obtain ⟨d,p,yes⟩ := cert j
  exact ⟨(f j).dir,_,mw,Table.hit yes hs hk h (of_decide_eq_true (List.mem_filter.mp jm).2)⟩

def bandCheck (f : Selector) (s k : ℕ) (rows : List Plan) : Bool :=
  match rows with
  | [] => true
  | ids::rest => success f s k ids && bandCheck f s (k+1) rest

theorem bandSound {f : Selector} {s k : ℕ} {rows : List Plan} (hs : s ≤ 173)
    (ok : bandCheck f s k rows) (cert : Certified f)
    (j : ℕ) (hj : 20+j ≤ s) (lo : k ≤ j) (hi : j < k + rows.length) : Row s j := by
  induction rows generalizing k with
  | nil => simp at hi; omega
  | cons ids rest ih =>
    rw [bandCheck,Bool.and_eq_true] at ok
    by_cases e : k = j
    · subst k; exact row ids hs hj ok.1 cert
    · simp only [List.length_cons] at hi
      exact ih ok.2 (by omega) (by omega)

#print axioms Table.hit
#print axioms row
#print axioms bandSound
end Erdos151.Cap21.Nested.Trio
