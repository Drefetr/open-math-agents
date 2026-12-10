import Order67PEmptyEightZeroPairTerminalRows

/-! Basic k=6 terminal row facts for the eight-spoke neighborhood. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)

open Classical in
theorem eight_spoke_terminal_discards_three_bare_low_neighbors
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {x : Fin 67}
    (hx8 : spokes G H x = 8)
    (hSelected : bareContacts G (J \ H) x = 5) :
    ((lows H).filter (Bare G x) \ (J \ H)).card = 3 := by
  let C := (lows H).filter (Bare G x)
  let P := (J \ H).filter (Bare G x)
  have hC : C.card = 8 := by
    change bareContacts G (lows H) x = 8
    exact hx8
  have hP : P.card = 5 := by
    change bareContacts G (J \ H) x = 5
    exact hSelected
  have hPsub : P ⊆ C := by
    intro y hy
    obtain ⟨hyJH, hyBare⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ y, (mem_sdiff.mp hyJH).2⟩, hyBare⟩
  have hCard := card_sdiff_of_subset hPsub
  rw [hC, hP] at hCard
  have hEq : C \ (J \ H) = C \ P := by
    ext y
    constructor
    · intro hy
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, ?_⟩
      intro hyP
      exact (mem_sdiff.mp hy).2 ((mem_filter.mp hyP).1)
    · intro hy
      refine mem_sdiff.mpr ⟨(mem_sdiff.mp hy).1, ?_⟩
      intro hyJH
      apply (mem_sdiff.mp hy).2
      have hyC := (mem_sdiff.mp hy).1
      have hyBare := (mem_filter.mp hyC).2
      exact mem_filter.mpr ⟨hyJH, hyBare⟩
  have hDiff : (C \ P).card = 3 := by omega
  rw [hEq]
  simpa [C] using hDiff

#print axioms eight_spoke_terminal_discards_three_bare_low_neighbors

end Erdos151.Order67.ThirteenHighThirteen
