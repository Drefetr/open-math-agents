import order67_lean.r13prices.Engine

namespace Erdos151.Order67.R13
open Exterior41
namespace Deck
variable {s : Deck} {r : Rate} {n x a p : Nat}

def Verified (s : Deck) (r : Rate) (n : Nat) : Prop :=
  ∀ i, i < n → WordOK r s.degree (s.atIndex i)

theorem empty (s : Deck) (r : Rate) : s.Verified r 0 := by
  intro i hi
  omega

theorem extend {j : Nat} (base : s.Verified r j) (ok : s.testRange r j n = true) :
    s.Verified r (j + n) := by
  induction n with
  | zero => exact base
  | succ n ih =>
    rw [testRange, Bool.and_eq_true] at ok
    intro i hi
    by_cases h : i < j+n
    · exact ih ok.2 i h
    · have e : i = j+n := by omega
      subst i
      unfold wordTest at ok
      have hh := ok.1
      dsimp only at hh
      have result := of_decide_eq_true hh
      exact result

theorem words_length (s : Deck) (n x : Nat) : (s.words n x).length = n := by
  induction n generalizing x <;> simp [words, *]

private theorem row_spec (v : s.Verified r s.size) (h : s.checkRow n x a p = true) :
    (∀ w ∈ s.words n x, WordOK r s.degree w) ∧
    (∀ t ∈ (s.words n x).map token, p ≤ t) ∧
    ((s.words n x).map token).Pairwise (· ≤ ·) ∧
    (a + (s.words n x).sum) % 137438953472 ≤ limit s.degree := by
  induction n generalizing x a p with
  | zero =>
    simp only [checkRow, Nat.ble_eq] at h
    simp only [words, List.mem_nil_iff, false_implies, implies_true, List.map_nil,
      List.sum_nil, Nat.add_zero, true_and]
    exact ⟨.nil, h⟩
  | succ n ih =>
    simp only [checkRow, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨bound, first⟩, next⟩ := h
    obtain ⟨good, lower, sorted, test⟩ := ih next
    rw [words, List.map_cons, List.pairwise_cons, List.sum_cons]
    refine ⟨?_, ?_, ⟨lower, sorted⟩, ?_⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact v _ bound
      · exact good _ hw
    · intro t ht
      rcases List.mem_cons.mp ht with rfl | ht
      · exact first
      · exact Nat.le_trans first (lower _ ht)
    · rw [← Nat.add_assoc]
      exact test

theorem valid_row (lo : 8 ≤ s.degree) (hi : s.degree ≤ 12)
    (v : s.Verified r s.size) (h : s.checkRow s.degree x 0 0 = true) :
    Valid r (s.row x) := by
  obtain ⟨good, _, sorted, test⟩ := row_spec v h
  rw [Nat.zero_add] at test
  have sums := sum_words lo hi (s.words_length _ _) good test
  refine ⟨lo, hi, (List.length_map ..).trans (s.words_length _ _), sorted, ?_, sums⟩
  change ∀ t ∈ (s.words s.degree x).map token, _
  intro t ht
  obtain ⟨w, hw, rfl⟩ := List.mem_map.mp ht
  exact (good w hw).1

private theorem scan_sound (lo : 8 ≤ s.degree) (hi : s.degree ≤ 12)
    (v : s.Verified r s.size) (h : s.scan n x = true) : Sound r (s.decode n x) := by
  induction n generalizing x with
  | zero => simp [Sound, decode]
  | succ n ih =>
    rw [scan, Bool.and_eq_true] at h
    intro y hy
    rw [decode, List.mem_cons] at hy
    rcases hy with rfl | hy
    · exact valid_row lo hi v h.1
    · exact ih h.2 y hy

theorem expand_sound {bs : List Block} (lo : 8 ≤ s.degree) (hi : s.degree ≤ 12)
    (v : s.Verified r s.size) (h : bs.all s.check = true) :
    Sound r (s.expand bs) := by
  intro y hy
  obtain ⟨b, hb, member⟩ := List.mem_flatMap.mp hy
  exact scan_sound lo hi v (n := b.count) (x := b.bits) (List.all_eq_true.mp h b hb) y member

theorem decode_length (s : Deck) (n x : Nat) : (s.decode n x).length = n := by
  induction n generalizing x <;> simp [decode, *]

theorem expand_length (s : Deck) (bs : List Block) :
    (s.expand bs).length = (bs.map Block.count).sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    unfold expand at *
    simp only [List.flatMap_cons, List.length_append, ih, rows, decode_length,
      List.map_cons, List.sum_cons]

theorem mem_decode {y : Row} : y ∈ s.decode n x ↔
    ∃ i < n, y = s.row ((x >>> (i * s.width)) % (2^s.width)) := by
  induction n generalizing x with
  | zero => simp [decode]
  | succ n ih =>
    rw [decode, List.mem_cons, ih]
    constructor
    · rintro (e | ⟨i, hi, e⟩)
      · exact ⟨0, Nat.zero_lt_succ _, by simp only [Nat.zero_mul, Nat.shiftRight_zero]; exact e⟩
      · refine ⟨i+1, Nat.succ_lt_succ hi, ?_⟩
        rw [Nat.succ_mul, Nat.add_comm, Nat.shiftRight_add]
        exact e
    · rintro ⟨i, hi, e⟩
      cases i with
      | zero => exact Or.inl (by simp only [Nat.zero_mul, Nat.shiftRight_zero] at e; exact e)
      | succ i =>
        refine Or.inr ⟨i, Nat.lt_of_succ_lt_succ hi, ?_⟩
        rw [Nat.succ_mul, Nat.add_comm, Nat.shiftRight_add] at e
        exact e

theorem mem_expand {bs : List Block} {y : Row} :
    y ∈ s.expand bs ↔ ∃ b ∈ bs, ∃ i < b.count,
      y = s.row ((b.bits >>> (i * s.width)) % (2^s.width)) := by
  simp only [expand, List.mem_flatMap, rows, mem_decode]
end Deck

theorem all_cons {α : Type} {f : α → Bool} {b : α} {bs : List α}
    (h : f b = true) (hs : bs.all f = true) : (b :: bs).all f = true := by
  rw [List.all_cons, h, hs]
  rfl

theorem Sound.append {r : Rate} {xs ys : List Row} (hx : Sound r xs) (hy : Sound r ys) :
    Sound r (xs ++ ys) := by
  intro x h
  exact (List.mem_append.mp h).elim (hx x) (hy x)

theorem Sound.nonpositive {r : Rate} {xs : List Row} (h : Sound r xs) :
    Nonpositive (book xs r) := by
  rintro d _ _ ⟨ts, mem, rfl, rfl⟩
  exact (h (d, ts) mem).2.2.2.2.2.2

end Erdos151.Order67.R13
