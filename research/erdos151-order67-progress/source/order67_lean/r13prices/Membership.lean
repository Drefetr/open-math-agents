import order67_lean.r13prices.Data
import order67_lean.r13prices.Soundness

/-! Addressing a row in the generated catalogue never inspects its score.
The block lists are in replay order. An address counts from zero in a block. -/
namespace Erdos151.Order67.R13

def Stored (s : Deck) (bs : List Block) (x : Row) : Prop :=
  ∃ b ∈ bs, ∃ i < b.count,
    x = s.row ((b.bits >>> (i * s.width)) % (2^s.width))

theorem mem_filteredRows {x : Row} :
    x ∈ filteredRows ↔ Stored deck8 blocks8 x ∨ Stored deck9 blocks9 x ∨
      Stored deck10 blocks10 x ∨ Stored deck11 blocks11 x ∨ Stored deck12 blocks12 x := by
  simp only [filteredRows, List.mem_append, rows8, rows9, rows10, rows11, rows12,
    Deck.mem_expand, Stored, or_assoc]

theorem member_of_address {s : Deck} {bs : List Block} {b : Block} {i : Nat}
    (hb : b ∈ bs) (hi : i < b.count) :
    s.row ((b.bits >>> (i * s.width)) % (2^s.width)) ∈ s.expand bs :=
  Deck.mem_expand.mpr ⟨b, hb, i, hi, rfl⟩

theorem Deck.degree_of_mem {x : Row} {s : Deck} {bs : List Block}
    (h : x ∈ s.expand bs) : x.1 = s.degree := by
  obtain ⟨_, _, _, _, rfl⟩ := Deck.mem_expand.mp h
  rfl

theorem Deck.get_word (s : Deck) {i n : Nat} (x : Nat) (hi : i < n) :
    (s.words n x)[i]? = some (s.atIndex ((x >>> (12*i)) % 4096)) := by
  induction n generalizing i x with
  | zero => omega
  | succ n ih =>
    rw [words]
    cases i with
    | zero =>
      rw [Nat.mul_zero, Nat.shiftRight_zero]
      rfl
    | succ i =>
      rw [List.getElem?_cons_succ, Nat.mul_succ, Nat.add_comm, Nat.shiftRight_add]
      exact ih _ (Nat.lt_of_succ_lt_succ hi)

theorem Deck.get_token (s : Deck) {i : Nat} (x : Nat) (hi : i < s.degree) :
    (s.row x).2[i]? =
      some (token (s.atIndex ((x >>> (12*i)) % 4096))) := by
  simp only [row, List.getElem?_map, s.get_word x hi, Option.map_some]

theorem book_of_mem {d : Nat} {ts : List Nat} (h : (d,ts) ∈ filteredRows) :
    book filteredRows rates d (links ts) (net rates d ts) :=
  ⟨ts, h, rfl, rfl⟩

theorem book_iff {d : Nat} {l v : Int} :
    book filteredRows rates d l v ↔
      ∃ ts, (d, ts) ∈ filteredRows ∧ l = links ts ∧ v = net rates d ts := Iff.rfl

end Erdos151.Order67.R13
