import PriceBasis19

/-!
# Universal row checks for the order-19 support and length blocks
No ambient data are assumed. Both statuses, all marked and bare degrees
and all possible contacts into the active set are covered by everyRowAt.
-/

namespace Erdos151.Cap18.Q19

set_option maxRecDepth 10000
set_option maxHeartbeats 0


def part (p : Block) (i : Nat) : Bool :=
  (List.range 4).all fun j =>
    let m := 4*i+j
    m == 1 || (List.range (19-m)).all fun b =>
      (List.range (b+1)).all fun a =>
        (List.range (m+1)).all fun q =>
          p.check ⟨m,b,a,q,false⟩ && (q < 8 || p.check ⟨m,b,a,q,true⟩)

theorem joinParts (p : Block)
    (a : part p 0 = true) (b : part p 1 = true) (c : part p 2 = true)
    (d : part p 3 = true) (e : part p 4 = true) : p.valid = true := by
  apply List.all_eq_true.mpr
  intro m hm
  have cap : m < 19 := List.mem_range.mp hm
  have tot : part p (m / 4) = true := by
    have : m/4=0 ∨ m/4=1 ∨ m/4=2 ∨ m/4=3 ∨ m/4=4 := by omega
    rcases this with h | h | h | h | h
    · rw [h]; exact a
    · rw [h]; exact b
    · rw [h]; exact c
    · rw [h]; exact d
    · rw [h]; exact e
  have atM := List.all_eq_true.mp tot (m%4) (List.mem_range.mpr (by omega))
  dsimp only at atM
  rw [show 4*(m/4)+m%4 = m by omega] at atM
  exact atM

end Erdos151.Cap18.Q19
