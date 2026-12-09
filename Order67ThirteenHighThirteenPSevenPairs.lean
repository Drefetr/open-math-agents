import Order67ThirteenHighThirteenPSevenSupport

/-!
# Exterior-pair bookkeeping at seven `(10,8)` highs

For a terminal `I` at a high `u`, the selected high neighbours of `u` are
exactly the high bare neighbours `H.filter (Bare G u)`.  If another high `v`
belongs to the terminal, then the two neighbour sets are disjoint: a common
vertex would be selected and bare adjacent to the selected vertex `v`.

Consequently, if a terminal selects three other isolated hubs, the three
two-element exterior pairs are pairwise disjoint.  A family of three disjoint
pairs cannot all meet a two-element set.  This is the counting engine behind the
one-edge, matching and four-vertex-path component exclusions.
-/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ElevenHighThirteen (lows spokes effective)
open Erdos151.Order67.ManyHigh (bareRow bare_row_cut spokeDeficit markedShortage)
open Erdos151.Order67.TwelveHighUpper (bare_row_card bare_row_independent
  eightTenHighs exclusiveLows)

variable {G : SimpleGraph (Fin 67)} {H Iu : Finset (Fin 67)}

open Classical in
/-- Two selected high vertices of a terminal have disjoint high-neighbour sets. -/
theorem terminal_pairs_disjoint_of_selected
    {u v : Fin 67} (T : EightTenThirteenTerminal G H u Iu)
    (hvIu : v ∈ Iu) :
    Disjoint (H.filter (Bare G u)) (H.filter (Bare G v)) := by
  classical
  apply Finset.disjoint_left.mpr
  intro w hwu hwv
  have hwIH := T.oldHighs hwu
  have hwI : w ∈ Iu := (mem_inter.mp hwIH).1
  have hwBv : Bare G v w := (mem_filter.mp hwv).2
  exact T.independent hwI hvIu hwBv.1.ne' hwBv.1.symm

open Classical in
/-- If three terminals cyclically select the other two hubs, their three
exterior pairs are pairwise disjoint. -/
theorem three_hub_pairs_pairwise_disjoint
    {u1 u2 u3 : Fin 67} {I1 I2 I3 : Finset (Fin 67)}
    (T1 : EightTenThirteenTerminal G H u1 I1)
    (T2 : EightTenThirteenTerminal G H u2 I2)
    (h12 : u2 ∈ I1) (h13 : u3 ∈ I1) (h23 : u3 ∈ I2) :
    Disjoint (H.filter (Bare G u1)) (H.filter (Bare G u2)) ∧
      Disjoint (H.filter (Bare G u1)) (H.filter (Bare G u3)) ∧
      Disjoint (H.filter (Bare G u2)) (H.filter (Bare G u3)) := by
  exact ⟨terminal_pairs_disjoint_of_selected T1 h12,
    terminal_pairs_disjoint_of_selected T1 h13,
    terminal_pairs_disjoint_of_selected T2 h23⟩

open Classical in
/-- Three pairwise disjoint sets cannot all meet a set of cardinality at most
two. -/
theorem three_disjoint_sets_meet_two
    {E p1 p2 p3 : Finset (Fin 67)}
    (hE : E.card ≤ 2)
    (hd12 : Disjoint p1 p2) (hd13 : Disjoint p1 p3) (hd23 : Disjoint p2 p3)
    (h1 : (p1 ∩ E).Nonempty) (h2 : (p2 ∩ E).Nonempty) (h3 : (p3 ∩ E).Nonempty) :
    False := by
  classical
  obtain ⟨e1, he1⟩ := h1
  obtain ⟨e2, he2⟩ := h2
  obtain ⟨e3, he3⟩ := h3
  have he1p : e1 ∈ p1 := (mem_inter.mp he1).1
  have he1E : e1 ∈ E := (mem_inter.mp he1).2
  have he2p : e2 ∈ p2 := (mem_inter.mp he2).1
  have he2E : e2 ∈ E := (mem_inter.mp he2).2
  have he3p : e3 ∈ p3 := (mem_inter.mp he3).1
  have he3E : e3 ∈ E := (mem_inter.mp he3).2
  have h12 : e1 ≠ e2 := by
    intro h
    have : e1 ∈ p2 := h ▸ he2p
    exact Finset.disjoint_left.mp hd12 he1p this
  have h13 : e1 ≠ e3 := by
    intro h
    have : e1 ∈ p3 := h ▸ he3p
    exact Finset.disjoint_left.mp hd13 he1p this
  have h23 : e2 ≠ e3 := by
    intro h
    have : e2 ∈ p3 := h ▸ he3p
    exact Finset.disjoint_left.mp hd23 he2p this
  have hsub : ({e1, e2, e3} : Finset (Fin 67)) ⊆ E := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact he1E
    · exact he2E
    · exact he3E
  have hcard3 : ({e1, e2, e3} : Finset (Fin 67)).card = 3 := by
    rw [show ({e1, e2, e3} : Finset (Fin 67)) = insert e1 (insert e2 {e3}) from rfl,
      card_insert_of_notMem (by simp [h12, h13]),
      card_insert_of_notMem (by simp [h23]), card_singleton]
  have := card_le_card hsub
  omega

#print axioms terminal_pairs_disjoint_of_selected
#print axioms three_hub_pairs_pairwise_disjoint
#print axioms three_disjoint_sets_meet_two

end Erdos151.Order67.ThirteenHighThirteen
