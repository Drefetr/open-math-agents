import Order67ElevenAnchorLinkBudget

/-! Ramsey bounds for eleven-anchor links. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor
variable {G : SimpleGraph (Fin 67)}

/-- Every ordinary link has the relevant Ramsey bound for its private size. -/
theorem eleven_anchor_link_caps {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I) :
    let p := (privateGroup (G := G) I a).card
    let A := tenAnchorLink (G := G) I a
    (p = 0 → A.card ≤ 8) ∧ (p = 1 → A.card ≤ 5) ∧
      (p = 2 → A.card ≤ 2) ∧ (p = 3 → A.card = 0) := by
  classical
  let P := privateGroup (G := G) I a
  let A := tenAnchorLink (G := G) I a
  have hTriangle : G.CliqueFreeOn (A : Set (Fin 67)) 3 := ten_anchor_link_triangle_free hG
  have hSmall (J : Finset (Fin 67)) (hJA : J ⊆ A) (hInd : G.IsIndepSet J) :
      J.card + P.card ≤ 3 := by
    exact eleven_anchor_link_independent_budget hG hNo14 hI hSize ha hInd hJA
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro hp
    change P.card = 0 at hp
    apply triangleFree_independentThree_card_le_eight hTriangle
    intro J hJ hInd
    have h := hSmall J hJ hInd
    omega
  · intro hp
    change P.card = 1 at hp
    apply triangleFree_independentTwo_card_le_five hTriangle
    intro J hJ hInd
    have h := hSmall J hJ hInd
    omega
  · intro hp
    change P.card = 2 at hp
    have hClique : G.IsClique (A : Set (Fin 67)) := by
      intro x hx y hy hne
      by_contra hxy
      have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
        intro b hb c hc _ hbc
        simp only [mem_coe, mem_insert, mem_singleton] at hb hc
        rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
        · exact G.irrefl hbc
        · exact hxy hbc
        · exact hxy hbc.symm
        · exact G.irrefl hbc
      have hSub : ({x, y} : Finset (Fin 67)) ⊆ A := by
        intro z hz
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl <;> assumption
      have h := hSmall _ hSub hPair
      have hCard : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
      omega
    by_contra! hBig
    change 2 < A.card at hBig
    obtain ⟨T, hTA, hTCard⟩ := exists_subset_card_eq (show 3 ≤ A.card by omega)
    exact hTriangle (coe_subset.mpr hTA) ⟨hClique.subset (coe_subset.mpr hTA), hTCard⟩
  · intro hp
    change P.card = 3 at hp
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hSingleton : G.IsIndepSet ({x} : Finset (Fin 67)) := by
      intro y hy z hz hne _
      simp only [mem_coe, mem_singleton] at hy hz
      exact hne (hy.trans hz.symm)
    have hSub : ({x} : Finset (Fin 67)) ⊆ A := singleton_subset_iff.mpr hx
    have h := hSmall _ hSub hSingleton
    simp only [card_singleton] at h
    omega

/-- A size-two private group forces its ordinary residual link to be a clique. -/
theorem eleven_anchor_size_two_link_clique {I : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11) (ha : a ∈ I)
    (hp : (privateGroup (G := G) I a).card = 2) :
    G.IsClique (tenAnchorLink (G := G) I a : Set (Fin 67)) := by
  classical
  intro x hx y hy hne
  by_contra hxy
  have hPair : G.IsIndepSet ({x, y} : Finset (Fin 67)) := by
    intro b hb c hc _ hbc
    simp only [mem_coe, mem_insert, mem_singleton] at hb hc
    rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
    · exact G.irrefl hbc
    · exact hxy hbc
    · exact hxy hbc.symm
    · exact G.irrefl hbc
  have hSub : ({x, y} : Finset (Fin 67)) ⊆ tenAnchorLink (G := G) I a := by
    intro z hz
    simp only [mem_insert, mem_singleton] at hz
    rcases hz with rfl | rfl <;> assumption
  have h := eleven_anchor_link_independent_budget hG hNo14 hI hSize ha hPair hSub
  have hCard : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
  rw [hp, hCard] at h
  omega

end Erdos151.Order67
