import order67_lean.failure65.Side

/-! Lower bounds on contacts and prescribed edges for the orientation exceptions. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

theorem groups_edges {K : Host} {X P Q : Set67}
    (xp : ∀ u, P u → X u) (xq : ∀ u, Q u → X u) (dis : ∀ u, P u → ¬ Q u) :
    edges (cut K P) + edges (cut K Q) ≤ edges (cut K X) := by
  rw [edge_total,edge_total,edge_total,← total_add]
  apply total_le
  intro i
  rw [← total_add]
  apply total_le
  intro j
  unfold keep
  split
  · next h =>
    have inX : (cut K X).adj i j ∧ i < j :=
      ⟨⟨h.1.1,xp _ h.1.2.1,xp _ h.1.2.2⟩,h.2⟩
    have outQ : ¬ ((cut K Q).adj i j ∧ i < j) := fun g => dis i h.1.2.1 g.1.2.1
    rw [if_neg outQ,if_pos inX]
    omega
  · split
    · next h =>
      have inX : (cut K X).adj i j ∧ i < j :=
        ⟨⟨h.1.1,xq _ h.1.2.1,xq _ h.1.2.2⟩,h.2⟩
      simp [inX]
    · split <;> omega

private theorem group_contact {K : Host} {W X A B : Set67} {u : V}
    (wa : ∀ i, A i → W i) (wb : ∀ i, B i → W i) (g : Group K X A B u) :
    2 ≤ into K W u ∧
    (∀ z, W z → K.adj u z → ¬ A z → ¬ B z → 3 ≤ into K W u) := by
  obtain ⟨_,i,j,ai,bj,ij,ui,uj⟩ := g
  let U := fun x => W x ∧ K.adj u x
  let T := fun x => x = i ∨ x = j
  have sub : ∀ x, T x → U x := by
    rintro x (rfl|rfl)
    · exact ⟨wa _ ai,ui⟩
    · exact ⟨wb _ bj,uj⟩
  have pair : count (fun x => x = i) < count T :=
    count_lt (fun _ h => .inl h) (show T j from .inr rfl)
      (fun e => K.loopless i (e ▸ ij))
  rw [count_singleton] at pair
  have := count_mono sub
  unfold into
  change 2 ≤ count U ∧ (∀ z, W z → K.adj u z → ¬ A z → ¬ B z → 3 ≤ count U)
  refine ⟨by omega,?_⟩
  intro z wz uz az bz
  have := count_lt sub (show U z from ⟨wz,uz⟩)
    (fun h => h.elim (fun e => az (e.symm ▸ ai)) (fun e => bz (e.symm ▸ bj)))
  omega

/-- Two disjoint families see edges to C. A row also in the AB family
sees at least three positions and pays for both contributions. -/
theorem groups_mass {K : Host} {W X A B C : Set67}
    (wa : ∀ i, A i → W i) (wb : ∀ i, B i → W i) (wc : ∀ i, C i → W i)
    (ab : ∀ i, A i → ¬ B i) (ac : ∀ i, A i → ¬ C i) (bc : ∀ i, B i → ¬ C i)
    (dis : ∀ u, Group K X A C u → ¬ Group K X B C u) :
    (count (Group K X A B) : Int) + 2 * count (Group K X A C) +
      2 * count (Group K X B C) ≤ mass K X W := by
  unfold mass
  rw [← indicator,← indicator,← indicator,← total_mul,← total_mul,← total_add,← total_add]
  apply total_le
  intro u
  by_cases gab : Group K X A B u
  · have lo := (group_contact wa wb gab).1
    obtain ⟨_,i,j,ai,bj,_,ui,uj⟩ := id gab
    by_cases gac : Group K X A C u
    · have three := (group_contact wa wc gac).2 j (wb _ bj) uj
        (fun h => ab _ h bj) (bc _ bj)
      simp only [keep,gab,gac,dis _ gac,gab.1,if_true,if_false]
      omega
    by_cases gbc : Group K X B C u
    · have three := (group_contact wb wc gbc).2 i (wa _ ai) ui (ab _ ai) (ac _ ai)
      simp only [keep,gab,gac,gbc,gab.1,if_true,if_false]
      omega
    simp only [keep,gab,gac,gbc,gab.1,if_true,if_false]
    omega
  by_cases gac : Group K X A C u
  · have := (group_contact wa wc gac).1
    simp only [keep,gab,gac,dis _ gac,gac.1,if_true,if_false]
    omega
  by_cases gbc : Group K X B C u
  · have := (group_contact wb wc gbc).1
    simp only [keep,gab,gac,gbc,gbc.1,if_true,if_false]
    omega
  simp only [keep,gab,gac,gbc,if_false]
  split <;> omega

end Erdos151.Order67.Failure
