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
/-- If the non-isolate part of `P` has independence number at most two, then a
terminal at an isolated hub selects every other isolated hub. -/
theorem selected_isolates_of_alpha_two
    {Q : Finset (Fin 67)} {u v w : Fin 67} {Iu : Finset (Fin 67)}
    (T : EightTenThirteenTerminal G H u Iu)
    (hP : eightTenHighs G H = Q ∪ {u, v, w})
    (hQ2 : ∀ J : Finset (Fin 67), J ⊆ Q →
      G.IsIndepSet (J : Set (Fin 67)) → J.card ≤ 2)
    (hvw : v ≠ w)
    (huIu : u ∉ Iu)
    (hS4 : (Iu ∩ eightTenHighs G H).card = 4) :
    v ∈ Iu ∧ w ∈ Iu := by
  classical
  let P := eightTenHighs G H
  let S := Iu ∩ P
  have hSind : G.IsIndepSet (S : Set (Fin 67)) := by
    intro x hx y hy hxy hadj
    exact T.independent (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy hadj
  have hSsub : S ⊆ Q ∪ ({v, w} : Finset (Fin 67)) := by
    intro x hx
    have hxP : x ∈ P := (mem_inter.mp hx).2
    have hxI : x ∈ Iu := (mem_inter.mp hx).1
    have hxP' : x ∈ Q ∪ {u, v, w} := by
      rw [← hP]; exact hxP
    rcases mem_union.mp hxP' with hxQ | hxUVW
    · exact mem_union_left _ hxQ
    · have hxu : x ≠ u := fun h => huIu (h ▸ hxI)
      have : x ∈ ({v, w} : Finset (Fin 67)) := by
        rcases mem_insert.mp hxUVW with rfl | hxVW
        · exact absurd rfl hxu
        · exact hxVW
      exact mem_union_right _ this
  have hSQle : (S ∩ Q).card ≤ 2 := by
    apply hQ2 (S ∩ Q) inter_subset_right
    intro x hx y hy hxy hadj
    exact hSind (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy hadj
  have hSVle : (S ∩ ({v, w} : Finset (Fin 67))).card ≤ 2 := by
    have hsub : S ∩ ({v, w} : Finset (Fin 67)) ⊆ ({v, w} : Finset (Fin 67)) :=
      inter_subset_right
    have hle := card_le_card hsub
    rw [show ({v, w} : Finset (Fin 67)).card = 2 from card_pair hvw] at hle
    exact hle
  have hunion : (S ∩ Q) ∪ (S ∩ ({v, w} : Finset (Fin 67))) = S := by
    apply Finset.Subset.antisymm
    · intro x hx
      simp only [Finset.mem_union, Finset.mem_inter] at hx
      rcases hx with hx | hx
      · exact hx.1
      · exact hx.1
    · intro x hx
      have hx' := hSsub hx
      simp only [Finset.mem_union] at hx'
      rcases hx' with hxQ | hxVW
      · exact mem_union_left _ (mem_inter.mpr ⟨hx, hxQ⟩)
      · exact mem_union_right _ (mem_inter.mpr ⟨hx, hxVW⟩)
  have hcardUnion : ((S ∩ Q) ∪ (S ∩ ({v, w} : Finset (Fin 67)))).card ≤
      (S ∩ Q).card + (S ∩ ({v, w} : Finset (Fin 67))).card :=
    card_union_le _ _
  rw [hunion, hS4] at hcardUnion
  have hSV2 : (S ∩ ({v, w} : Finset (Fin 67))).card = 2 := by omega
  have hVWsub : ({v, w} : Finset (Fin 67)) ⊆ S := by
    have hEq : S ∩ ({v, w} : Finset (Fin 67)) = ({v, w} : Finset (Fin 67)) := by
      apply eq_of_subset_of_card_le inter_subset_right
      rw [show ({v, w} : Finset (Fin 67)).card = 2 from card_pair hvw]
      omega
    intro x hx
    have : x ∈ S ∩ ({v, w} : Finset (Fin 67)) := by rw [hEq]; exact hx
    exact (mem_inter.mp this).1
  constructor
  · exact (mem_inter.mp (hVWsub (by simp))).1
  · exact (mem_inter.mp (hVWsub (by simp))).1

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

open Classical in
/-- Three isolates whose terminals select one another, with all three exterior
pairs meeting the same two-element set, are impossible. -/
theorem three_isolates_forced_pairs_impossible
    {u1 u2 u3 : Fin 67} {I1 I2 I3 : Finset (Fin 67)}
    (T1 : EightTenThirteenTerminal G H u1 I1)
    (T2 : EightTenThirteenTerminal G H u2 I2)
    (h12 : u2 ∈ I1) (h13 : u3 ∈ I1) (h23 : u3 ∈ I2)
    {E : Finset (Fin 67)} (hE : E.card ≤ 2)
    (hm1 : ((H.filter (Bare G u1)) ∩ E).Nonempty)
    (hm2 : ((H.filter (Bare G u2)) ∩ E).Nonempty)
    (hm3 : ((H.filter (Bare G u3)) ∩ E).Nonempty) :
    False := by
  obtain ⟨hd12, hd13, hd23⟩ :=
    three_hub_pairs_pairwise_disjoint (I3 := I3) T1 T2 h12 h13 h23
  exact three_disjoint_sets_meet_two hE hd12 hd13 hd23 hm1 hm2 hm3

#print axioms terminal_pairs_disjoint_of_selected
#print axioms three_hub_pairs_pairwise_disjoint
#print axioms selected_isolates_of_alpha_two
#print axioms three_isolates_forced_pairs_impossible
#print axioms three_disjoint_sets_meet_two

end Erdos151.Order67.ThirteenHighThirteen
