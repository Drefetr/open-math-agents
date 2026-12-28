import DownTable174

/-! Evaluate all 25 strict margins at once. Each successful lane must
    also have verified host, peak and terminal bounds for this direction. -/
namespace Erdos151.Cap21.Down
open Erdos151.PriceCheck Erdos151.Cap21.Replay Word

def column (w : ℤ) : V 25 (readAt w) where
  raw := w
  r := 10000000000
  ok := (List.range 25).all fun i => decide (digit w i ≤ 20000000000)
  spec := by
    intro h i hi
    have := of_decide_eq_true (List.all_eq_true.mp h i (List.mem_range.mpr hi))
    have := (digit_range w i).1
    unfold readAt
    omega

def Table.constant (a : Table) (s k : ℕ) : ℤ :=
  (a.dir.dir.b.reserve:ℤ)*19 - 20*(s:ℤ)*a.dir.dir.b.f + (a.dir.dir.rate:ℤ)*(40*(174-s:ℕ)) - (a.dir.dir.counter:ℤ)*((s-20-k)/11:ℕ) - (a.dir.localRate:ℤ)*(348*((s-30:ℕ):ℤ)) - ((174-s:ℕ):ℤ)*readAt a.off s -
    2*((174-s:ℕ):ℤ)*readAt a.idle k - 2*((s-(k+1):ℕ):ℤ)*readAt a.shift k - 1

def Table.margins (a : Table) (s k : ℕ) :=
  let v := (V.scale (base179 k) (column a.K)).sub (V.scale (discount179 s k) (column a.J))
  let v := v.add (V.const _ (a.constant s k))
  ((v.sub (V.mul (s-(k+1)) (column a.stay))).sub (V.mul k (column a.pre))).sub (column a.last)

def Table.hits (a : Table) (s k : ℕ) :=
  let v := a.margins s k
  if has a.support s && has a.deletions k && v.ok && decide (v.r < H) &&
      (List.range 25).all (fun i => decide (digit a.mask i ≤ 1))
  then band 25 a.mask v.sign else 0

theorem Table.hit {a : Table} {d : Inputs} (v : a.Valid d) {s k i : ℕ}
    (hs : s ≤ 174) (hk : 20+k ≤ s) (hi : i < 25)
    (hit : digit (a.hits s k) i ≠ 0) : Fits a.dir s k ((i:ℤ)+2) (a.bounds s k i) := by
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

def union (x y : ℤ) : ℤ := (bits 25 x ||| bits 25 y : ℕ)

private theorem union_digit (x y : ℤ) {i : ℕ} (hi : i < 25) :
    digit (union x y) i = ((digit x i).toNat ||| (digit y i).toNat : ℕ) := by
  rw [← bits_digit x hi, ← bits_digit y hi, Int.toNat_natCast, Int.toNat_natCast,
    ← Nat.or_mod_two_pow, ← Nat.or_div_two_pow, Int.natCast_emod,
    Int.natCast_ediv,pow_mul,Int.natCast_pow]
  rfl

abbrev Selector := ℕ → Table
def Certified (f : Selector) : Prop := ∀ j, ∃ d, (f j).Valid d

def collect (f : Selector) (s k : ℕ) : List ℕ → ℤ
  | [] => 0
  | j::js => union ((f j).hits s k) (collect f s k js)

def Row (s k : ℕ) := ∀ m : ℤ, 2 ≤ m → m ≤ 26 → ∃ a l, Fits a s k m l

theorem row {f : Selector} {s k : ℕ} (ids : List ℕ)
    (hs : s ≤ 174) (hk : 20+k ≤ s) (ok : collect f s k ids = ones 25)
    (cert : Certified f) : Row s k := by
  intro m lo hi
  let i := (m-2).toNat
  have h : i < 25 := by unfold i; omega
  have use (ls : List ℕ) (hit : digit (collect f s k ls) i ≠ 0) :
      ∃ a l, Fits a s k ((i:ℤ)+2) l := by
    induction ls with
    | nil => simp [collect,digit] at hit
    | cons j js ih =>
      rw [collect,union_digit _ _ h] at hit
      by_cases e : digit ((f j).hits s k) i = 0
      · refine ih fun z => ?_
        simp [e,z] at hit
      · obtain ⟨d,v⟩ := cert j
        exact ⟨_,_,Table.hit v hs hk h e⟩
  rw [show m = (i:ℤ)+2 by unfold i; omega]
  exact use ids (by rw [ok,one_digit h]; decide)

def bandCheck (f : Selector) (s k : ℕ) (rows : List (List ℕ)) : Bool :=
  match rows with
  | [] => true
  | ids::rest => decide (collect f s k ids = ones 25) && bandCheck f s (k+1) rest

theorem bandSound {f : Selector} {s k : ℕ} {rows : List (List ℕ)} (hs : s ≤ 174)
    (ok : bandCheck f s k rows) (cert : Certified f)
    (j : ℕ) (hj : 20+j ≤ s) (lo : k ≤ j) (hi : j < k + rows.length) : Row s j := by
  induction rows generalizing k with
  | nil => simp at hi; omega
  | cons ids rest ih =>
    rw [bandCheck,Bool.and_eq_true,decide_eq_true_eq] at ok
    by_cases e : k = j
    · subst k; exact row ids hs hj ok.1 cert
    · simp only [List.length_cons] at hi
      exact ih ok.2 (by omega) (by omega)

#print axioms Table.hit
#print axioms row
#print axioms bandSound
end Erdos151.Cap21.Down
