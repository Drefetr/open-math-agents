import order67_lean.r13prices.R13Interface

/-! Exact common-degree digits and decimal supply and demand for Round 13. -/

namespace Erdos151.Order67.R13

/-- The terms correspond to the five possible excesses of the common neighbours. -/
def encode (ws : List Nat) : Nat := (ws.map fun w => 16^w).sum

def pack (b k s d : Nat) : Nat := 100*(1048576*b+k) + 10*s + d

variable {ws : List Nat} {b k s d i : Nat}

theorem encode_perm {vs : List Nat} (perm : ws.Perm vs) : encode ws = encode vs := by
  induction perm with
  | nil => rfl
  | cons w h ih =>
    change 16^w + _ = 16^w + _
    exact congrArg (16^w + ·) ih
  | swap x y xs => exact Nat.add_left_comm _ _ _
  | trans _ _ ih jh => exact ih.trans jh

theorem encode_counts (bound : ∀ w ∈ ws, w ≤ 4) :
    encode ws = ws.count 0 + 16 * ws.count 1 + 256 * ws.count 2 +
      4096 * ws.count 3 + 65536 * ws.count 4 ∧
    ws.count 0 + ws.count 1 + ws.count 2 + ws.count 3 + ws.count 4 = ws.length := by
  induction ws with
  | nil => decide
  | cons w ws ih =>
    obtain ⟨value, size⟩ := ih (fun a ha => bound a (List.mem_cons_of_mem _ ha))
    have hi := bound w List.mem_cons_self
    have cases : w = 0 ∨ w = 1 ∨ w = 2 ∨ w = 3 ∨ w = 4 := by omega
    have step : encode (w :: ws) = 16^w + encode ws := rfl
    rw [step, value]
    rcases cases with rfl|rfl|rfl|rfl|rfl <;>
      simp <;> omega

theorem encode_lt (size : ws.length ≤ 8) (bound : ∀ w ∈ ws, w ≤ 4) :
    encode ws < 1048576 := by
  obtain ⟨value, total⟩ := encode_counts bound
  omega

theorem encode_digit (size : ws.length ≤ 8) (bound : ∀ w ∈ ws, w ≤ 4) (hi : i ≤ 4) :
    encode ws / 16^i % 16 = ws.count i := by
  obtain ⟨value, total⟩ := encode_counts bound
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases cases with rfl|rfl|rfl|rfl|rfl
  · omega
  · have : encode ws / 16^1 = ws.count 1 + 16 * ws.count 2 + 256 * ws.count 3 +
        4096 * ws.count 4 := by omega
    rw [this]
    omega
  · have : encode ws / 16^2 = ws.count 2 + 16 * ws.count 3 + 256 * ws.count 4 := by omega
    rw [this]
    omega
  · have : encode ws / 16^3 = ws.count 3 + 16 * ws.count 4 := by omega
    rw [this]
    omega
  · have : encode ws / 16^4 = ws.count 4 := by omega
    rw [this]
    omega

/-- The complete token fits the signed 32-bit integer used by both generators. -/
theorem pack_lt (hb : b ≤ 4) (hk : k < 1048576) (hs : s ≤ 9) (hd : d ≤ 9) :
    pack b k s d < 2147483648 := by
  unfold pack
  omega

theorem demand_pack (hd : d ≤ 9) : demand (pack b k s d) = d := by
  unfold demand pack
  omega

theorem supply_pack (hs : s ≤ 9) (hd : d ≤ 9) : supply (pack b k s d) = s := by
  unfold supply pack
  omega

theorem code_pack (hk : k < 1048576) (hs : s ≤ 9) (hd : d ≤ 9) :
    code (pack b k s d) = k := by
  unfold code pack
  omega

theorem other_pack (hk : k < 1048576) (hs : s ≤ 9) (hd : d ≤ 9) :
    other (pack b k s d) = b := by
  unfold other pack
  omega

theorem common_pack (size : ws.length ≤ 8) (bound : ∀ w ∈ ws, w ≤ 4)
    (hs : s ≤ 9) (hd : d ≤ 9) : common (pack b (encode ws) s d) = ws.length := by
  unfold common
  rw [code_pack (encode_lt size bound) hs hd]
  have digits := @encode_digit ws
  rw [show List.range 5 = [0,1,2,3,4] from rfl]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero]
  rw [digits (i := 0) size bound (by decide), digits (i := 1) size bound (by decide),
    digits (i := 2) size bound (by decide), digits (i := 3) size bound (by decide),
    digits (i := 4) size bound (by decide)]
  have := (encode_counts bound).2
  omega

end Erdos151.Order67.R13
