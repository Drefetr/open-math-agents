import CubeDesign
import CubeDiameter
import OuterBase

namespace Price58
open Finset
variable {α : Type} [DecidableEq α] [Fintype α] {k h : ℕ}

/-- Independent families in the threshold cube have at most neighbourhood
size. The equality cases are exactly all open neighbourhoods. -/
theorem cube_support (dim : Fintype.card α = 3*k+1) (hk : 1 ≤ k)
    {t : Finset (Finset α)} (free : ∀ x ∈ t, Disjoint (cubeN k x) t) :
    t.card ≤ (cubeN k (∅ : Finset α)).card ∧
      (t.card = (cubeN k (∅ : Finset α)).card ↔ ∃ v, t = cubeN k v) := by
  have n : 2*k+2 ≤ (univ : Finset α).card := by rw [card_univ, dim]; omega
  have d : ∀ x ∈ t, ∀ y ∈ t, dist x y ≤ 2*k := by
    intro x hx y hy
    exact le_of_not_gt fun big => disjoint_left.mp (free y hy) (mem_N.mpr big) hx
  obtain ⟨size,exactCase⟩ := cube_diameter (show 2*k+1 ≤ (univ : Finset α).card by omega)
    (fun x _ => subset_univ x) d
  rw [N_card dim]
  refine ⟨size,?_,?_⟩
  · intro eq
    obtain ⟨c,_,hc⟩ := exactCase n eq
    exact ⟨opposite c,by rw [N_ball dim, opposite_flip, hc]⟩
  · rintro ⟨v,rfl⟩
    exact N_card dim v

theorem IsCube.ranked {D : Design (Finset α) h} (cube : IsCube k D) : Ranked D := by
  intro t free
  rw [cube.neigh] at free
  rw [cube.S]
  obtain ⟨sz,eq⟩ := cube_support cube.dim (by have := cube.big; omega) free
  exact ⟨sz,fun he => (cube.supp t).mpr (eq.mp he)⟩

theorem unbounded_design (h : ℕ) :
    ∃ k : ℕ, h < k ∧ ∃ D : Design (Finset (Fin (3*k+1))) h, IsCube k D ∧ Ranked D := by
  obtain ⟨k,hk,D,cube⟩ := grouped_cube h
  exact ⟨k,hk,D,cube,cube.ranked⟩

end Price58
