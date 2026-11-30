import ResidualComparisonCounts
import ResidualRamseyInputs
import RootedColoringLowDegree

open Finset
open scoped BigOperators Classical

namespace Erdos151.Residual

open Erdos151.RootedColoring (GoodEdgeColoring exists_rooted_edge_coloring_degree_seven)

/-- The unrooted degree-eight coloring theorem on a fixed vertex order. -/
def DegreeEightColoringOn (n : ℕ) : Prop :=
  ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], G.CliqueFree 4 →
    (∀ v, G.degree v ≤ 8) → ∃ c : Fin n → Fin n → Bool, GoodEdgeColoring G c

variable {W : Type*} {n : ℕ}

/-- The residual open neighborhood of any vertex of a `K₄`-free host is
ambient-safe. Its edges have the center as a common neighbor. -/
theorem ambientSafe_neighborFinset (G : SimpleGraph W) (emb : Fin n ↪ W)
    (hG : G.CliqueFree 4) (root : Fin n) :
    AmbientSafe G emb ((G.comap emb).neighborFinset root) := by
  let Q := G.comap emb
  constructor
  · intro a b ha hb hbare
    exact hbare.2 ⟨emb root, (Q.mem_neighborFinset root a |>.mp ha).symm,
      (Q.mem_neighborFinset root b |>.mp hb).symm⟩
  · intro a b c ha hb hc hab hbc hca
    have hlocal : G.CliqueFreeOn (G.neighborSet (emb root)) 3 := by
      simpa using (SimpleGraph.CliqueFreeOn.of_succ G (n := 3)
        (hG.cliqueFreeOn (s := Set.univ)) (Set.mem_univ (emb root)))
    refine hlocal (t := {emb a, emb b, emb c}) ?_
      (SimpleGraph.is3Clique_iff.mpr ⟨emb a, emb b, emb c, hab, hca.symm, hbc, rfl⟩)
    intro x hx
    simp only [Finset.mem_coe, mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact (Q.mem_neighborFinset root a).mp ha
    · exact (Q.mem_neighborFinset root b).mp hb
    · exact (Q.mem_neighborFinset root c).mp hc

private theorem residual_degree_le_eight (G : SimpleGraph W) (emb : Fin n ↪ W)
    (hG : G.CliqueFree 4) (hNoNine : ∀ S, AmbientSafe G emb S → S.card ≤ 8) (x : Fin n) :
    (G.comap emb).degree x ≤ 8 := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  exact hNoNine _ (ambientSafe_neighborFinset G emb hG x)

/-- The two color comparisons bound the number of ambient nonbare residual edges. -/
theorem nonbare_edge_density_budget (G : SimpleGraph W) (emb : Fin n ↪ W)
    (hG : G.CliqueFree 4) (hNoNine : ∀ S, AmbientSafe G emb S → S.card ≤ 8)
    (hColor : DegreeEightColoringOn n) {minimumEdges : ℕ}
    (hDensity : RamseyDensityAt n minimumEdges) :
    (nonbareGraph G emb).edgeFinset.card + 2 * minimumEdges ≤ 8 * n := by
  let B := nonbareGraph G emb
  let Q := G.comap emb
  have hQ : Q.CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap emb G).isContained
  have hB : B.CliqueFree 4 := hQ.anti (nonbareGraph_le G emb)
  have hdeg := residual_degree_le_eight G emb hG hNoNine
  obtain ⟨color, hcolor⟩ := hColor B hB (fun x =>
    (B.degree_le_of_le (v := x) (nonbareGraph_le G emb)).trans (hdeg x))
  have hlower (keep : Bool) : minimumEdges ≤ (comparisonGraph G emb color hcolor.1 keep).edgeFinset.card :=
    hDensity _ (comparisonGraph_cliqueFree G emb color hcolor keep)
      (fun S hS => hNoNine S (ambientSafe_of_comparison_indep G emb color hcolor keep S hS))
  have hcount := comparison_edges_add_nonbare G emb color hcolor.1
  have hsum : (∑ x : Fin n, Q.degree x) ≤ ∑ _x : Fin n, 8 :=
    Finset.sum_le_sum (fun x _ => hdeg x)
  rw [Q.sum_degrees_eq_twice_card_edges] at hsum
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  change 2 * (G.comap emb).edgeFinset.card ≤ n * 8 at hsum
  have htrue := hlower true
  have hfalse := hlower false
  omega

private theorem comparison_degree_lower {r : ℕ} (G : SimpleGraph W) (emb : Fin n ↪ W)
    (root : Fin n) (color : Fin n → Fin n → Bool)
    (hgood : GoodEdgeColoring (nonbareGraph G emb) color) (keep : Bool)
    (hNoNine : ∀ S, AmbientSafe G emb S → S.card ≤ 8) (hRamsey : RamseyEightOn r) :
    n ≤ (comparisonGraph G emb color hgood.1 keep).degree root + r :=
  degree_lower_of_no_independent_nine _ root (comparisonGraph_cliqueFree G emb color hgood keep)
    hRamsey (fun S hS => hNoNine S (ambientSafe_of_comparison_indep G emb color hgood keep S hS))

/-- Pointwise degree counting avoids the Ramsey density inputs. At least
five vertices beyond the Ramsey order suffice for maximum nonbare degree six. -/
theorem nonbare_degree_budget {r : ℕ} (G : SimpleGraph W) (emb : Fin n ↪ W)
    (root : Fin n) (hG : G.CliqueFree 4) (hNoNine : ∀ S, AmbientSafe G emb S → S.card ≤ 8)
    (hColor : DegreeEightColoringOn n) (hRamsey : RamseyEightOn r) :
    2 * n + (nonbareGraph G emb).degree root ≤ 16 + 2 * r := by
  let B := nonbareGraph G emb
  have hQ : (G.comap emb).CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap emb G).isContained
  have hB : B.CliqueFree 4 := hQ.anti (nonbareGraph_le G emb)
  have hdeg := residual_degree_le_eight G emb hG hNoNine
  obtain ⟨c, hgood⟩ := hColor B hB (fun x =>
    (B.degree_le_of_le (v := x) (nonbareGraph_le G emb)).trans (hdeg x))
  have hcount := comparison_degrees_add_nonbare G emb c hgood.1 root
  have hblue := comparison_degree_lower G emb root c hgood true hNoNine hRamsey
  have hred := comparison_degree_lower G emb root c hgood false hNoNine hRamsey
  have hroot := hdeg root
  omega

/-- A residual with no ambient-safe nine-set has at most eight vertices more
than the order in the Ramsey premise. -/
theorem residual_order_le {r : ℕ} (G : SimpleGraph W) (emb : Fin n ↪ W)
    (hG : G.CliqueFree 4) (hNoNine : ∀ S, AmbientSafe G emb S → S.card ≤ 8)
    (hColor : DegreeEightColoringOn n) (hRamsey : RamseyEightOn r) : n ≤ r + 8 := by
  by_contra! hlarge
  have hpos : 0 < n := by omega
  have hcount := nonbare_degree_budget G emb ⟨0, hpos⟩ hG hNoNine hColor hRamsey
  omega

/-- Every vertex of a residual of order at least `r + 5` with no ambient-safe
nine-set has at least `n - r` ambient bare neighbors inside the residual. -/
theorem residual_bare_degree_lower {r : ℕ} (G : SimpleGraph W) (emb : Fin n ↪ W)
    (root : Fin n) (hG : G.CliqueFree 4) (hSize : r + 5 ≤ n)
    (hNoNine : ∀ S, AmbientSafe G emb S → S.card ≤ 8)
    (hColor : DegreeEightColoringOn n) (hRamsey : RamseyEightOn r) :
    n ≤ (univ.filter fun x => ambientBare G (emb root) (emb x)).card + r := by
  let B := nonbareGraph G emb
  have hQ : (G.comap emb).CliqueFree 4 := hG.comap (SimpleGraph.Embedding.comap emb G).isContained
  have hB : B.CliqueFree 4 := hQ.anti (nonbareGraph_le G emb)
  have hLow : ∀ x, B.degree x ≤ 7 := by
    intro x
    have hbudget := nonbare_degree_budget G emb x hG hNoNine hColor hRamsey
    change (nonbareGraph G emb).degree x ≤ 7
    omega
  obtain ⟨c, hgood, hroot⟩ := exists_rooted_edge_coloring_degree_seven B root hB hLow
  have hred := comparison_degree_lower G emb root c hgood false hNoNine hRamsey
  rw [comparison_degree_eq_bare_of_root_blue G emb c hgood.1 root hroot] at hred
  exact hred

/-- A residual of order at least `r + 5` without an ambient-safe nine-set cannot
contain an active vertex of a core whose nonisolated degrees are at least eight. -/
theorem core_degree_lt_eight_of_no_safe_nine {r : ℕ} [Fintype W]
    (G core : SimpleGraph W) (emb : Fin n ↪ W) (root : Fin n) (hSize : r + 5 ≤ n)
    (hG : G.CliqueFree 4) (hMax : G.degree (emb root) ≤ 12) (hSub : core ≤ G)
    (hCore : ∀ x, core.Adj (emb root) x → ∃ w, G.Adj (emb root) w ∧ G.Adj x w)
    (hNoNine : ∀ S, AmbientSafe G emb S → S.card ≤ 8)
    (hColor : DegreeEightColoringOn n)
    (hRamsey : RamseyEightOn r) : core.degree (emb root) < 8 := by
  have hCount := ambient_bare_count_add_core_degree_le G core (emb root) hSub hCore
  have hBare := residual_bare_count_le_ambient G emb root
  have hLower := residual_bare_degree_lower G emb root hG hSize hNoNine hColor hRamsey
  omega

end Erdos151.Residual
