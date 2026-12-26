import WalkBase

/-! Neighbourhood and initial live-set facts from GeneralContactEstimates
and GeneralCap14Walk. This extract is for standalone verification. -/
namespace Erdos151.GeneralContactEstimates

theorem graphSafe_neighbourhood {N : ℕ} {G : SimpleGraph (Fin N)}
    (h4 : G.CliqueFree 4) (v : Fin N) :
    graphSafe G (fun x => G.Adj v x) := by
  constructor
  · intro x hx y hy z hz h
    simp only [graphTri] at h
    let s : Finset (Fin N) := {v, x, y, z}
    have hvx : v ≠ x := G.ne_of_adj hx
    have hvy : v ≠ y := G.ne_of_adj hy
    have hvz : v ≠ z := G.ne_of_adj hz
    have hxy : x ≠ y := G.ne_of_adj h.1
    have hxz : x ≠ z := (G.ne_of_adj h.2.2).symm
    have hyz : y ≠ z := G.ne_of_adj h.2.1
    have hclique : G.IsClique (s : Set (Fin N)) := by
      intro a ha b hb hne
      have ha' : a ∈ s := by simpa using ha
      have hb' : b ∈ s := by simpa using hb
      have hmem : ∀ (t : Fin N), t ∈ s ↔ t = v ∨ t = x ∨ t = y ∨ t = z := by
        intro t
        simp [s]
      rw [hmem] at ha' hb'
      rcases ha' with rfl | rfl | rfl | rfl <;>
        rcases hb' with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact (hne rfl).elim
        | exact hx | exact G.adj_symm hx
        | exact hy | exact G.adj_symm hy
        | exact hz | exact G.adj_symm hz
        | exact h.1 | exact G.adj_symm h.1
        | exact h.2.1 | exact G.adj_symm h.2.1
        | exact h.2.2 | exact G.adj_symm h.2.2
    have hcard : s.card = 4 := by
      rw [Finset.card_eq_four]
      exact ⟨v, x, y, z, hvx, hvy, hvz, hxy, hxz, hyz, rfl⟩
    exact h4 s ⟨hclique, hcard⟩
  · intro x hx y hy hbare
    exact hbare.2 ⟨v, hx, hy⟩

theorem graphDegree_le_of_cap {N : ℕ} {G : SimpleGraph (Fin N)} {C : ℕ}
    (h4 : G.CliqueFree 4) (cap : graphCap G C) (v : Fin N) :
    graphDegree G v ≤ C := by
  have h := cap (fun x => G.Adj v x) (graphSafe_neighbourhood h4 v)
  simpa [graphDegree, gcount, graphSupport] using h


end Erdos151.GeneralContactEstimates

namespace Erdos151.GeneralLower.PaidDeletion.DirectBand
open Finset
open scoped Classical
variable {n : ℕ} {G : SimpleGraph (Fin n)} {v : Fin n}

@[simp] theorem mem_activeSet : v ∈ activeSet G ↔ active G v := by simp [activeSet]

theorem root_live (G : SimpleGraph (Fin n)) : liveSet G univ = activeSet G := by
  ext v
  simp only [liveSet_univ,mem_activeSet]

end Erdos151.GeneralLower.PaidDeletion.DirectBand
