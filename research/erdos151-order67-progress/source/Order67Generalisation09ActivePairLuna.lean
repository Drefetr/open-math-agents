import Order67Generalisation08Order25Parity
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Tactic

/-! Local common-neighbour consequences of the G09 propagation argument. -/

namespace Erdos151.Generalisation09

open Finset SimpleGraph

variable {n s : ℕ} {G : SimpleGraph (Fin n)} [DecidableRel G.Adj]

/-- Adjoining a vertex whose contacts into a safe set are independent preserves
safety, provided every new edge has an ambient triangle witness. -/
theorem safe_insert_independent_contacts
    (N : Finset (Fin n)) (x : Fin n) (hN : Erdos151.Generalisation08.SafeSet G N)
    (hxN : x ∉ N)
    (hContactInd : ∀ a ∈ N, ∀ b ∈ N, G.Adj x a → G.Adj x b → ¬ G.Adj a b)
    (hWitness : ∀ a ∈ N, G.Adj x a → ∃ z, G.Adj x z ∧ G.Adj a z) :
    Erdos151.Generalisation08.SafeSet G (insert x N) := by
  constructor
  · intro a ha b hb c hc hTri
    by_cases hax : a = x
    · subst a
      rcases Finset.mem_insert.mp hb with rfl | hbN
      · exact (hTri.1.ne rfl).elim
      · rcases Finset.mem_insert.mp hc with rfl | hcN
        · exact (hTri.2.1.ne rfl).elim
        · exact (hContactInd b hbN c hcN hTri.1 hTri.2.1) hTri.2.2
    · rcases Finset.mem_insert.mp ha with rfl | haN
      · exact (hax rfl).elim
      · by_cases hbx : b = x
        · subst b
          rcases Finset.mem_insert.mp hc with rfl | hcN
          · exact (hTri.2.2.ne rfl).elim
          · exact (hContactInd a haN c hcN hTri.1.symm hTri.2.2) hTri.2.1
        · by_cases hcx : c = x
          · subst c
            rcases Finset.mem_insert.mp hb with rfl | hbN
            · exact (hTri.2.2.ne rfl).elim
            · exact (hContactInd a haN b hbN hTri.2.1.symm hTri.2.2.symm) hTri.1
          · rcases Finset.mem_insert.mp hb with rfl | hbN
            · exact (hbx rfl).elim
            · rcases Finset.mem_insert.mp hc with rfl | hcN
              · exact (hcx rfl).elim
              · exact hN.1 a haN b hbN c hcN hTri
  · intro a ha b hb hAdj
    rcases Finset.mem_insert.mp ha with rfl | haN
    · rcases Finset.mem_insert.mp hb with rfl | hbN
      · exact (hAdj.ne rfl).elim
      · exact hWitness b hbN hAdj
    · rcases Finset.mem_insert.mp hb with rfl | hbN
      · obtain ⟨z, hxz, haz⟩ := hWitness a haN hAdj.symm
        exact ⟨z, haz, hxz⟩
      · exact hN.2 a haN b hbN hAdj

/-- With no safe set of size `s+1`, an active nonedge pair in a root's
neighbourhood has some second common neighbour. -/
theorem active_nonedge_has_some_second_common
    (hFour : G.CliqueFree 4)
    (hReg : ∀ v, G.degree v = s)
    (hNoSafe : ∀ S : Finset (Fin n),
      Erdos151.Generalisation08.SafeSet G S → S.card ≤ s)
    {v x y : Fin n}
    (hxv : G.Adj v x) (hyv : G.Adj v y) (hxy : ¬ G.Adj x y)
    (hActiveX : ∃ a ∈ G.neighborFinset v, G.Adj x a) :
    ∃ z, z ≠ v ∧ G.Adj x z ∧ G.Adj y z := by
  classical
  by_contra hNoSecond
  let Ny := G.neighborFinset y
  have hxNy : x ∉ Ny := by
    intro hx
    exact hxy ((G.mem_neighborFinset y x).mp hx).symm
  have hContactY (w : Fin n) (hw : w ∈ Ny) (hxw : G.Adj x w) : w = v := by
    by_contra hwv
    have hyw : G.Adj y w := (G.mem_neighborFinset y w).mp hw
    exact hNoSecond ⟨w, hwv, hxw, hyw⟩
  have hNySafe : Erdos151.Generalisation08.SafeSet G Ny :=
    Erdos151.Generalisation08.neighborhood_safe_of_four_free G hFour y
  have hContactInd : ∀ a ∈ Ny, ∀ b ∈ Ny, G.Adj x a → G.Adj x b → ¬ G.Adj a b := by
    intro a ha b hb hxa hxb hab
    have hav : a = v := hContactY a ha hxa
    have hbv : b = v := hContactY b hb hxb
    subst a
    subst b
    exact hab.ne rfl
  have hWitness : ∀ a ∈ Ny, G.Adj x a → ∃ z, G.Adj x z ∧ G.Adj a z := by
    intro a ha hxa
    have hav : a = v := hContactY a ha hxa
    subst a
    obtain ⟨z, hz, hxz⟩ := hActiveX
    exact ⟨z, hxz, (G.mem_neighborFinset v z).mp hz⟩
  have hNewSafe := safe_insert_independent_contacts Ny x hNySafe hxNy hContactInd hWitness
  have hNewCard : (insert x Ny).card = s + 1 := by
    rw [card_insert_of_notMem hxNy, G.card_neighborFinset_eq_degree, hReg y]
  have hBound := hNoSafe (insert x Ny) hNewSafe
  omega

/-- A column of size two outside the root neighbourhood would itself produce
a forbidden safe extension, when both endpoints are active. -/
theorem second_common_lies_in_root_neighborhood
    (hFour : G.CliqueFree 4)
    (hReg : ∀ v, G.degree v = s)
    (hNoSafe : ∀ S : Finset (Fin n),
      Erdos151.Generalisation08.SafeSet G S → S.card ≤ s)
    (hCodegree : ∀ a b, a ≠ b → ¬ G.Adj a b →
      (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2)
    {v x y z : Fin n}
    (hxv : G.Adj v x) (hyv : G.Adj v y) (hxyNe : x ≠ y) (hxy : ¬ G.Adj x y)
    (hActiveX : ∃ a ∈ G.neighborFinset v, G.Adj x a)
    (hActiveY : ∃ a ∈ G.neighborFinset v, G.Adj y a)
    (hzx : G.Adj x z) (hzy : G.Adj y z) (hzv : z ≠ v) : G.Adj v z := by
  classical
  by_contra hvz
  let C := G.neighborFinset v ∩ G.neighborFinset z
  have hxC : x ∈ C := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v x).mpr hxv,
    (G.mem_neighborFinset z x).mpr hzx.symm⟩
  have hyC : y ∈ C := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v y).mpr hyv,
    (G.mem_neighborFinset z y).mpr hzy.symm⟩
  have hCcard : C.card ≤ 2 := hCodegree v z hzv.symm hvz
  have hCsub : C ⊆ {x, y} := by
    intro w hw
    by_cases hwx : w = x
    · simp [hwx]
    · by_cases hwy : w = y
      · simp [hwy]
      · have hyw : y ≠ w := fun h => hwy h.symm
        have hxw : x ≠ w := Ne.symm hwx
        have hxNot : x ∉ ({y, w} : Finset (Fin n)) := by simp [hxyNe, hxw]
        have hyNot : y ∉ ({w} : Finset (Fin n)) := by simp [hyw]
        have hthree : ({x, y, w} : Finset (Fin n)).card = 3 := by
          rw [card_insert_of_notMem hxNot, card_insert_of_notMem hyNot]
          simp
        have hsubset : ({x, y, w} : Finset (Fin n)) ⊆ C := by
          intro u hu
          simp only [mem_insert, mem_singleton] at hu
          rcases hu with rfl | rfl | rfl
          · exact hxC
          · exact hyC
          · exact hw
        have hle := card_le_card hsubset
        omega
  let Nz := G.neighborFinset z
  have hvNz : v ∉ Nz := by
    intro hvN
    exact hvz ((G.mem_neighborFinset z v).mp hvN).symm
  have hContact : ∀ a ∈ Nz, G.Adj v a → a = x ∨ a = y := by
    intro a ha hva
    have haC : a ∈ C := Finset.mem_inter.mpr ⟨(G.mem_neighborFinset v a).mpr hva,
      (G.mem_neighborFinset z a).mpr ((G.mem_neighborFinset z a).mp ha)⟩
    have haXY : a ∈ ({x, y} : Finset (Fin n)) := hCsub haC
    rcases Finset.mem_insert.mp haXY with hax | hay
    · exact Or.inl hax
    · exact Or.inr (Finset.mem_singleton.mp hay)
  have hContactInd : ∀ a ∈ Nz, ∀ b ∈ Nz, G.Adj v a → G.Adj v b → ¬ G.Adj a b := by
    intro a ha b hb hva hvb hab
    rcases hContact a ha hva with hax | hay <;>
      rcases hContact b hb hvb with hbx | hby
    · subst a; subst b; exact hab.ne rfl
    · subst a; subst b; exact hxy hab
    · subst a; subst b; exact hxy hab.symm
    · subst a; subst b; exact hab.ne rfl
  have hWitness : ∀ a ∈ Nz, G.Adj v a → ∃ w, G.Adj v w ∧ G.Adj a w := by
    intro a ha hva
    rcases hContact a ha hva with hax | hay
    · subst a
      obtain ⟨w, hw, hxw⟩ := hActiveX
      exact ⟨w, (G.mem_neighborFinset v w).mp hw, hxw⟩
    · subst a
      obtain ⟨w, hw, hyw⟩ := hActiveY
      exact ⟨w, (G.mem_neighborFinset v w).mp hw, hyw⟩
  have hNzSafe : Erdos151.Generalisation08.SafeSet G Nz :=
    Erdos151.Generalisation08.neighborhood_safe_of_four_free G hFour z
  have hNewSafe := safe_insert_independent_contacts Nz v hNzSafe hvNz hContactInd hWitness
  have hNewCard : (insert v Nz).card = s + 1 := by
    rw [card_insert_of_notMem hvNz, G.card_neighborFinset_eq_degree, hReg z]
  have hBound := hNoSafe (insert v Nz) hNewSafe
  omega

/-- Every active nonadjacent pair in a root's neighbourhood has a common
neighbour inside that neighbourhood, given the nonedge codegree cap two. -/
theorem active_nonedge_has_neighbour_in_root_neighborhood
    (hFour : G.CliqueFree 4)
    (hReg : ∀ v, G.degree v = s)
    (hNoSafe : ∀ S : Finset (Fin n),
      Erdos151.Generalisation08.SafeSet G S → S.card ≤ s)
    (hCodegree : ∀ a b, a ≠ b → ¬ G.Adj a b →
      (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 2)
    {v x y : Fin n}
    (hxv : G.Adj v x) (hyv : G.Adj v y) (hxyNe : x ≠ y) (hxy : ¬ G.Adj x y)
    (hActiveX : ∃ a ∈ G.neighborFinset v, G.Adj x a)
    (hActiveY : ∃ a ∈ G.neighborFinset v, G.Adj y a) :
    ∃ z ∈ G.neighborFinset v, G.Adj x z ∧ G.Adj y z := by
  obtain ⟨z, hzv, hzx, hzy⟩ :=
    active_nonedge_has_some_second_common hFour hReg hNoSafe hxv hyv hxy hActiveX
  have hvz := second_common_lies_in_root_neighborhood
    hFour hReg hNoSafe hCodegree hxv hyv hxyNe hxy hActiveX hActiveY hzx hzy hzv
  exact ⟨z, (G.mem_neighborFinset v z).mpr hvz, hzx, hzy⟩

#print axioms safe_insert_independent_contacts
#print axioms active_nonedge_has_some_second_common
#print axioms second_common_lies_in_root_neighborhood
#print axioms active_nonedge_has_neighbour_in_root_neighborhood

end Erdos151.Generalisation09
