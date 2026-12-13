import ResidualComparisonCounts
import Order67Reduction
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-! Sum the two triangle-free comparison colours on the original vertices. -/
namespace Erdos151.Order67.G14
open Finset SimpleGraph Residual RootedColoring
open scoped Classical

theorem ordinary_degree_split {n : Nat} (G : SimpleGraph (Fin n)) (v : Fin n) :
    (nonbareGraph G (Function.Embedding.refl _)).degree v + bareDegree G v = G.degree v := by
  classical
  let B := nonbareGraph G (Function.Embedding.refl _)
  let P := (univ : Finset (Fin n)).filter (Bare G v)
  have hSub : P ⊆ G.neighborFinset v := fun z hz => (G.mem_neighborFinset _ _).mpr (mem_filter.mp hz).2.1
  have hEq : G.neighborFinset v \ P = B.neighborFinset v := by
    ext z
    rw [mem_sdiff,B.mem_neighborFinset,G.mem_neighborFinset]
    change (G.Adj v z ∧ z∉P) ↔ G.Adj v z ∧ ∃ w, G.Adj v w ∧ G.Adj z w
    constructor
    · rintro ⟨ha,hp⟩
      refine ⟨ha,?_⟩
      by_contra hn
      exact hp (mem_filter.mpr ⟨mem_univ _,ha,fun ⟨w,hwv,hwz⟩ => hn ⟨w,hwv.symm,hwz.symm⟩⟩)
    · rintro ⟨ha,w,hvw,hzw⟩
      exact ⟨ha,fun hp => (mem_filter.mp hp).2.2 ⟨w,hvw.symm,hzw.symm⟩⟩
  have hs := card_sdiff_add_card_eq_card hSub
  rw [hEq,B.card_neighborFinset_eq_degree,G.card_neighborFinset_eq_degree] at hs
  exact hs

theorem colourable_degree_floor {n s t : Nat} (G : SimpleGraph (Fin n))
    (hn : ∀ T, Safe G T → T.card ≤ s)
    (floor : ∀ F : SimpleGraph (Fin n), F.CliqueFree 3 →
      (∀ T : Finset (Fin n), F.IsIndepSet T → T.card ≤ s) → t ≤ F.edgeFinset.card)
    (c : Fin n → Fin n → Bool) (good : GoodEdgeColoring (nonbareGraph G (Function.Embedding.refl _)) c) :
    4*t ≤ (∑ v, G.degree v) + ∑ v, bareDegree G v := by
  classical
  let e := Function.Embedding.refl (Fin n)
  let F (b : Bool) := comparisonGraph G e c good.1 b
  have hTF (b : Bool) : t ≤ (F b).edgeFinset.card := by
    apply floor _ (comparisonGraph_cliqueFree G e c good b)
    intro T hT
    have hs := ambientSafe_of_comparison_indep G e c good b T hT
    apply hn T
    exact ⟨fun a ha b hb c hc ⟨hab,hac,hbc⟩ => hs.2 ha hb hc hab hbc hac.symm,
      fun _ ha _ hb h => hs.1 ha hb ⟨h.1,fun ⟨w,haw,hbw⟩ => h.2 ⟨w,haw.symm,hbw.symm⟩⟩⟩
  have each (v : Fin n) : (F true).degree v + (F false).degree v = G.degree v + bareDegree G v := by
    have hh := comparison_degrees_add_nonbare G e c good.1 v
    change (F true).degree v + (F false).degree v + (nonbareGraph G e).degree v = 2 * G.degree v at hh
    have h₁ := ordinary_degree_split G v
    change (nonbareGraph G e).degree v + bareDegree G v = G.degree v at h₁
    omega
  have hs := sum_congr (s₁:=univ) rfl (fun v _ => each v)
  rw [sum_add_distrib,sum_add_distrib,(F true).sum_degrees_eq_twice_card_edges,
    (F false).sum_degrees_eq_twice_card_edges] at hs
  have h1 := hTF true
  have h2 := hTF false
  omega

#print axioms ordinary_degree_split
#print axioms colourable_degree_floor
end Erdos151.Order67.G14