import order67_lean.certificates.Host

namespace Erdos151.Order67.Certificates.H38

/-- Columns are packed low end first. Each starts with a four-bit word count. -/
def unpack : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, data =>
    let base := 2^(32 * (data % 16))
    (data / 16 % base) :: unpack n (data / 16 / base)

structure Block (a : Card) where
  size : Nat
  data : Nat
  checked : (unpack size data).all a.good = true

def Listed {a : Card} (blocks : List (Block a)) (c : Nat) : Prop :=
  ∃ r ∈ blocks, c ∈ unpack r.size r.data

theorem listed_good {a : Card} (blocks : List (Block a)) (c : Nat)
    (h : Listed blocks c) : a.good c = true := by
  obtain ⟨r, _, hr⟩ := h
  exact List.all_eq_true.mp r.checked c hr

end Erdos151.Order67.Certificates.H38
