import Order67BareEdges
import Critical
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite

/-! Standalone safe-set fragment, avoiding the external transversal import. -/
namespace Erdos151.Order67

open Finset SimpleGraph

/-- The number of vertices incident to at least six ambient bare edges. -/
noncomputable def highCount {n : ℕ} (G : SimpleGraph (Fin n)) : ℕ :=
  (univ.filter fun v => 6 ≤ bareDegree G v).card

/-- A safe set contains neither a triangle nor an ambient bare edge. -/
def Safe {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  (∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ¬ (G.Adj a b ∧ G.Adj a c ∧ G.Adj b c)) ∧
    ∀ a ∈ S, ∀ b ∈ S, ¬ Bare G a b

/-- An ordinary independent set meets both safety conditions. -/
theorem safe_of_isIndepSet {n : ℕ} {G : SimpleGraph (Fin n)} {S : Finset (Fin n)}
    (hS : G.IsIndepSet S) : Safe G S := by
  have noAdj {u v : Fin n} (hu : u ∈ S) (hv : v ∈ S) (h : G.Adj u v) : False :=
    hS hu hv h.ne h
  exact ⟨fun _ ha _ hb _ _ h => noAdj ha hb h.1, fun _ ha _ hb h => noAdj ha hb h.1⟩

/-- A graph with no safe fourteen-set has ordinary independence at most thirteen. -/
theorem indepNum_le_thirteen_of_no_safe_fourteen {n : ℕ} {G : SimpleGraph (Fin n)}
    (hNoSafe : ¬ ∃ S, 14 ≤ S.card ∧ Safe G S) : G.indepNum ≤ 13 := by
  by_contra! hLarge
  obtain ⟨S, hS⟩ := G.exists_isNIndepSet_indepNum
  exact hNoSafe ⟨S, hS.card_eq.symm ▸ hLarge, safe_of_isIndepSet hS.isIndepSet⟩


end Erdos151.Order67

namespace Erdos151
open Finset SimpleGraph
open scoped Classical

/-- The open neighbourhood is safe in a K₄-free graph. -/
theorem Pack_Clique151Pivot_good_neighborhood {n : ℕ} (G : SimpleGraph (Fin n))
    (h4 : G.CliqueFree 4) (v : Fin n) : Order67.Safe G (G.neighborFinset v) := by
  constructor
  · intro a ha b hb c hc tri
    have three : G.IsNClique 3 {a,b,c} := SimpleGraph.is3Clique_triple_iff.mpr tri
    apply h4 (insert v {a,b,c})
    apply three.insert
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl | rfl | rfl
    · exact (G.mem_neighborFinset ..).mp ha
    · exact (G.mem_neighborFinset ..).mp hb
    · exact (G.mem_neighborFinset ..).mp hc
  · intro a ha b hb edge
    exact edge.2 ⟨v,(G.mem_neighborFinset ..).mp ha,(G.mem_neighborFinset ..).mp hb⟩

/-- Link extension from the project's verified seven-position split.
Only a single edge can conflict with the split. If necessary, reverse it. -/
theorem Pack_FullNeighborhood_Threshold13Support_certified_link7
    (k : ℕ) (L : SimpleGraph (Fin k)) (small : k ≤ 7) (free : L.CliqueFree 3)
    (c : Fin k → Fin k → Bool) (sym : ∀ x y, c x y = c y x) :
    ∃ d : Fin k → Bool, ∀ x y, L.Adj x y → ¬ (d x = c x y ∧ d y = c x y) := by
  have tf : Order67.WitnessCore.TriangleFreeOn
      (GeneralLower.toOrderGraph L) (fun _ => True) := by
    intro x y z _ _ _ t
    exact free {x,y,z} (is3Clique_triple_iff.mpr ⟨t.1,L.adj_symm t.2.2,t.2.1⟩)
  have size : Order67.Reduction.count (fun _ : Fin k => True) ≤ 7 := by
    rw [GeneralLower.orderCount_eq_gcount]
    simpa [GeneralContactEstimates.gcount,GeneralContactEstimates.graphSupport] using small
  obtain ⟨b,one⟩ := Order67.WitnessCore.split_of_le_seven tf size
  by_cases hit : ∃ i j, L.Adj i j ∧ b i = c i j ∧ b j = c i j
  · obtain ⟨i,j,ij,h,g⟩ := hit
    refine ⟨fun x => !(b x), ?_⟩
    rintro x y xy ⟨p,q⟩
    have eq : b x = b y := by simpa using p.trans q.symm
    rcases one trivial trivial xy eq trivial trivial ij (h.trans g.symm)
      with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · have bad : (!b x) = b x := p.trans h.symm
      cases e : b x <;> simp [e] at bad
    · have bad : (!b x) = b x := p.trans ((sym x y).trans g.symm)
      cases e : b x <;> simp [e] at bad
  · exact ⟨b,fun x y xy bad => hit ⟨x,y,xy,bad⟩⟩

end Erdos151
