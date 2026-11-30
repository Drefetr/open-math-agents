import Mathlib.Combinatorics.SimpleGraph.Clique

namespace Erdos151.RootedColoring

private theorem no_four_clique {V : Type*} {G : SimpleGraph V} (hG : G.CliqueFree 4)
    {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c) (had : G.Adj a d)
    (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : G.Adj c d) : False := by
  classical
  apply hG ({a, b, c, d} : Finset V)
  rw [SimpleGraph.isNClique_iff]
  constructor
  · intro x hx y hy hxy
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with rfl | rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl | rfl <;>
      first | contradiction | assumption | (apply SimpleGraph.Adj.symm; assumption)
  · rw [Finset.card_insert_of_notMem
      (by simp [hab.ne, hac.ne, had.ne] : a ∉ ({b, c, d} : Finset V))]
    rw [Finset.card_triple_eq_three_iff.mpr ⟨hbc.ne, hbd.ne, hcd.ne⟩]

private theorem exists_side_of_predicate {V : Type*} (G : SimpleGraph V) (root : V)
    (P : V → Prop) (hroot : ¬ P root) (hneighbor : ∀ x, G.Adj root x → P x)
    (hinside : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → G.Adj c a → P a → P b → P c → False)
    (houtside : ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → G.Adj c a → ¬ P a → ¬ P b → ¬ P c → False) :
    ∃ side : V → Bool, side root = false ∧ (∀ x, G.Adj root x → side x = true) ∧
      ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → G.Adj c a →
        ¬ (side a = side b ∧ side b = side c) := by
  classical
  refine ⟨fun x => decide (P x), by simp [hroot], fun x hx => by simp [hneighbor x hx], ?_⟩
  intro a b c hab hbc hca hmono
  by_cases ha : P a <;> by_cases hb : P b <;> by_cases hc : P c
  all_goals first
    | exact hinside hab hbc hca ha hb hc
    | exact houtside hab hbc hca ha hb hc
    | simp [ha, hb, hc] at hmono

private theorem outside_triangle_free {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (root : V) (hG : G.CliqueFree 4) (outside : Finset V)
    (houtside : ∀ x, x ∈ outside ↔ x ≠ root ∧ ¬ G.Adj root x ∧ ∃ y, G.Adj x y)
    (hsmall : outside.card ≤ 3) (hrootdegree : G.degree root ≤ 8)
    (houtdegree : ∀ u ∈ outside, 8 ≤ G.degree u) :
    ∀ a ∈ outside, ∀ b ∈ outside, ∀ c ∈ outside,
      G.Adj a b → G.Adj b c → G.Adj c a → False := by
  classical
  have miss_bound {u : V} (hu : u ∈ outside) :
      ((G.neighborFinset root) \ (G.neighborFinset u)).card + 6 ≤ G.degree root := by
    have hnoncross : G.neighborFinset u \ G.neighborFinset root ⊆ outside.erase u := by
      intro x hx
      obtain ⟨hux, hnotRx⟩ := Finset.mem_sdiff.mp hx
      rw [SimpleGraph.mem_neighborFinset] at hux hnotRx
      have hxroot : x ≠ root := by
        intro heq
        subst x
        exact ((houtside u).mp hu).2.1 hux.symm
      exact Finset.mem_erase.mpr ⟨hux.ne', (houtside x).mpr ⟨hxroot, hnotRx, u, hux.symm⟩⟩
    have hnoncross_card := Finset.card_le_card hnoncross
    rw [Finset.card_erase_of_mem hu] at hnoncross_card
    have hu_card := Finset.card_sdiff_add_card_inter (G.neighborFinset u) (G.neighborFinset root)
    rw [Finset.inter_comm, SimpleGraph.card_neighborFinset_eq_degree] at hu_card
    have hroot_card := Finset.card_sdiff_add_card_inter (G.neighborFinset root) (G.neighborFinset u)
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hroot_card
    have hu_degree := houtdegree u hu
    omega
  intro a ha b hb c hc hab hbc hca
  let P := G.neighborFinset root
  let missing : V → Finset V := fun u => P \ G.neighborFinset u
  have hcover : P ⊆ (missing a ∪ missing b) ∪ missing c := by
    intro p hp
    by_cases hpa : p ∈ G.neighborFinset a
    · by_cases hpb : p ∈ G.neighborFinset b
      · by_cases hpc : p ∈ G.neighborFinset c
        · rw [SimpleGraph.mem_neighborFinset] at hpa hpb hpc
          exact (no_four_clique hG hab hca.symm hpa hbc hpb hpc).elim
        · simp [missing, hp, hpc]
      · simp [missing, hp, hpb]
    · simp [missing, hp, hpa]
  have hcount := Finset.card_le_card hcover
  change (G.neighborFinset root).card ≤ _ at hcount
  rw [SimpleGraph.card_neighborFinset_eq_degree] at hcount
  have hunion := Finset.card_union_le (missing a ∪ missing b) (missing c)
  have hpair := Finset.card_union_le (missing a) (missing b)
  have ha' : (missing a).card + 6 ≤ G.degree root := miss_bound ha
  have hb' : (missing b).card + 6 ≤ G.degree root := miss_bound hb
  have hc' : (missing c).card + 6 ≤ G.degree root := miss_bound hc
  omega

/-- A terminal graph admits a cut with no monochromatic triangle whose two sides
separate the root from all of its neighbors. The outside set consists of the
nonisolated vertices outside the closed root neighborhood. -/
theorem exists_terminal_side {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (root : V) (hG : G.CliqueFree 4) (outside : Finset V)
    (houtside : ∀ x, x ∈ outside ↔ x ≠ root ∧ ¬ G.Adj root x ∧ ∃ y, G.Adj x y)
    (hsmall : outside.card ≤ 3) (hrootdegree : G.degree root ≤ 8)
    (houtdegree : ∀ u ∈ outside, 8 ≤ G.degree u) :
    ∃ side : V → Bool, side root = false ∧ (∀ x, G.Adj root x → side x = true) ∧
      ∀ ⦃a b c⦄, G.Adj a b → G.Adj b c → G.Adj c a →
        ¬ (side a = side b ∧ side b = side c) := by
  classical
  have mem_outside {x y : V} (hx : ¬ G.Adj root x) (hy : ¬ G.Adj root y)
      (hxy : G.Adj x y) : x ∈ outside := by
    refine (houtside x).mpr ⟨?_, hx, y, hxy⟩
    intro heq
    subst x
    exact hy hxy
  refine exists_side_of_predicate G root (G.Adj root) G.irrefl (fun _ h => h) ?_ ?_
  · intro a b c hab hbc hca ha hb hc
    exact no_four_clique hG ha hb hc hab hca.symm hbc
  · intro a b c hab hbc hca ha hb hc
    exact outside_triangle_free G root hG outside houtside hsmall hrootdegree houtdegree
      a (mem_outside ha hb hab) b (mem_outside hb hc hbc) c (mem_outside hc ha hca) hab hbc hca

end Erdos151.RootedColoring
