import Order67PEmptyEightZeroPairK5Contract

/-! The tight K5 row leaves only the two single-leaf omission cases. -/

namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem zero_pair_k5_pairing_omits_single_leaf
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)}
    {x a d e b₁ b₂ c₁ c₂ A B C D E : Fin 67}
    (hCount : (H.filter (fun z => spokes G H z = 8)).card = 8)
    (hU : H.filter (fun z => spokes G H z = 8) = {x, a, d, e, b₁, b₂, c₁, c₂})
    (hX : H \ H.filter (fun z => spokes G H z = 8) = {A, B, C, D, E})
    (hxa : x ≠ a)
    (hCoreB : ({x, a, b₁, b₂} : Finset (Fin 67)).card = 4)
    (hCoreC : ({x, a, c₁, c₂} : Finset (Fin 67)).card = 4)
    (hCoreD : ({x, a, d, e} : Finset (Fin 67)).card = 4)
    (hCenterNodup : ([A, B, C, D, E] : List (Fin 67)).Nodup)
    (hOne : ∀ z ∈ H.filter (fun y => spokes G H y = 8), bareContacts G H z = 1)
    (hNoPair : ∀ u ∈ H.filter (fun y => spokes G H y = 8),
      ∀ v ∈ H.filter (fun y => spokes G H y = 8), u ≠ v → ¬ Bare G u v)
    (hAx : Bare G A x) (hAa : Bare G A a)
    (hBb₁ : Bare G B b₁) (hBb₂ : Bare G B b₂)
    (hCc₁ : Bare G C c₁) (hCc₂ : Bare G C c₂)
    (hDd : Bare G D d) (hEe : Bare G E e)
    (hJ : G.IsIndepSet J) (hAselected : A ∈ J)
    (hxOmit : x ∉ J)
    (hk5 : (J ∩ H.filter (fun z => spokes G H z = 8)).card = 5)
    (hSlack : (∑ z ∈ J ∩ H, (7 - spokes G H z)) +
        bareRemainingExcess G H J x +
        (∑ z ∈ (H \ J).erase x,
          (2 - bareContacts G (J ∩ H) z -
            (if z ∈ H.filter (fun y => spokes G H y = 8) then 1 else 0))) + 10 ≤
        2 * (J ∩ H.filter (fun y => spokes G H y = 8)).card) :
    (d ∉ J ∧ D ∈ J ∧ e ∈ J) ∨ (e ∉ J ∧ E ∈ J ∧ d ∈ J) := by
  let U := H.filter fun z => spokes G H z = 8
  have hUcard : U.card = 8 := by simpa [U] using hCount
  have hUx : x ∈ U := by change x ∈ H.filter _; rw [hU]; simp
  have hUa : a ∈ U := by change a ∈ H.filter _; rw [hU]; simp
  have hUd : d ∈ U := by change d ∈ H.filter _; rw [hU]; simp
  have hUe : e ∈ U := by change e ∈ H.filter _; rw [hU]; simp
  have hUb₁ : b₁ ∈ U := by change b₁ ∈ H.filter _; rw [hU]; simp
  have hUb₂ : b₂ ∈ U := by change b₂ ∈ H.filter _; rw [hU]; simp
  have hUc₁ : c₁ ∈ U := by change c₁ ∈ H.filter _; rw [hU]; simp
  have hUc₂ : c₂ ∈ U := by change c₂ ∈ H.filter _; rw [hU]; simp
  have hXeq : H \ U = {A, B, C, D, E} := by simpa [U] using hX
  have hXA : A ∈ H \ U := by rw [hXeq]; simp
  have hXB : B ∈ H \ U := by rw [hXeq]; simp
  have hXC : C ∈ H \ U := by rw [hXeq]; simp
  have hXD : D ∈ H \ U := by rw [hXeq]; simp
  have hXE : E ∈ H \ U := by rw [hXeq]; simp
  have haOmit : a ∉ J := by
    intro haJ
    have hAneA : A ≠ a := by
      intro hEq
      rw [hEq] at hXA
      exact (mem_sdiff.mp hXA).2 hUa
    exact hJ hAselected haJ hAneA hAa.1
  have hOmitPair : ({x, a} : Finset (Fin 67)) ⊆ U \ J := by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with h | h
    · rw [h]
      exact mem_sdiff.mpr ⟨hUx, hxOmit⟩
    · rw [h]
      exact mem_sdiff.mpr ⟨hUa, haOmit⟩
  have hOmitCard : (U \ J).card = 3 := by
    have hs := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hs
    change (U \ J).card + (J ∩ U).card = U.card at hs
    rw [hUcard, hk5] at hs
    omega
  have hNotSub : ¬ U \ J ⊆ {x, a} := by
    intro hsub
    have hle := card_le_card hsub
    have hPairCard : ({x, a} : Finset (Fin 67)).card = 2 := by simp [hxa]
    rw [hOmitCard, hPairCard] at hle
    omega
  obtain ⟨z, hzOmit, hzNotPair⟩ := Finset.not_subset.mp hNotSub
  have hzU : z ∈ U := (mem_sdiff.mp hzOmit).1
  have hzJ : z ∉ J := (mem_sdiff.mp hzOmit).2
  have hzNeX : z ≠ x := by
    intro hEq
    apply hzNotPair
    rw [hEq]
    simp
  have hzNeA : z ≠ a := by
    intro hEq
    apply hzNotPair
    rw [hEq]
    simp
  have hzOne := hOne z (by change z ∈ H.filter _; exact hzU)
  have hParentSelected (p : Fin 67) (hpH : p ∈ H) (hpNotU : p ∉ U)
      (hpz : Bare G p z) : p ∈ J :=
    zero_pair_k5_omitted_hub_forces_its_parent_selected (p := p)
      hJ hxOmit hNoPair hzOne hk5 hSlack (by change z ∈ H.filter _; exact hzU)
      hzJ hzNeX hpH (by change p ∉ H.filter _; exact hpNotU) hpz
  have hzCases : z = d ∨ z = e ∨ z = b₁ ∨ z = b₂ ∨ z = c₁ ∨ z = c₂ := by
    change z ∈ H.filter (fun y => spokes G H y = 8) at hzU
    rw [hU] at hzU
    simp only [mem_insert, mem_singleton] at hzU
    rcases hzU with hx | ha | hd | he | hb₁ | hb₂ | hc₁ | hc₂
    · exact False.elim (hzNotPair (by rw [hx]; simp))
    · exact False.elim (hzNotPair (by rw [ha]; simp))
    · exact Or.inl hd
    · exact Or.inr (Or.inl he)
    · exact Or.inr (Or.inr (Or.inl hb₁))
    · exact Or.inr (Or.inr (Or.inr (Or.inl hb₂)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl hc₁))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr hc₂))))
  have hCoreImpossible (T : Finset (Fin 67)) (hTcard : T.card = 4)
      (hTsub : T ⊆ U \ J) : False := by
    have hle := card_le_card hTsub
    rw [hTcard, hOmitCard] at hle
    omega
  rcases hzCases with hzD | hzE | hzB₁ | hzB₂ | hzC₁ | hzC₂
  · have hDsel : D ∈ J := hParentSelected D (mem_sdiff.mp hXD).1
      (mem_sdiff.mp hXD).2 (by rw [hzD]; exact hDd)
    have heJ : e ∈ J := by
      by_contra heOmit
      apply hCoreImpossible {x, a, d, e} hCoreD
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with hx | ha | hd | he
      · rw [hx]; exact mem_sdiff.mpr ⟨hUx, hxOmit⟩
      · rw [ha]; exact mem_sdiff.mpr ⟨hUa, haOmit⟩
      · rw [hd]; exact mem_sdiff.mpr ⟨hUd, by simpa [hzD] using hzJ⟩
      · rw [he]; exact mem_sdiff.mpr ⟨hUe, heOmit⟩
    exact Or.inl ⟨by simpa [hzD] using hzJ, hDsel, heJ⟩
  · have hEsel : E ∈ J := hParentSelected E (mem_sdiff.mp hXE).1
      (mem_sdiff.mp hXE).2 (by rw [hzE]; exact hEe)
    have hdJ : d ∈ J := by
      by_contra hdOmit
      apply hCoreImpossible {x, a, d, e} hCoreD
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with hx | ha | hd | he
      · rw [hx]; exact mem_sdiff.mpr ⟨hUx, hxOmit⟩
      · rw [ha]; exact mem_sdiff.mpr ⟨hUa, haOmit⟩
      · rw [hd]; exact mem_sdiff.mpr ⟨hUd, hdOmit⟩
      · rw [he]; exact mem_sdiff.mpr ⟨hUe, by simpa [hzE] using hzJ⟩
    exact Or.inr ⟨by simpa [hzE] using hzJ, hEsel, hdJ⟩
  · have hBsel : B ∈ J := hParentSelected B (mem_sdiff.mp hXB).1
      (mem_sdiff.mp hXB).2 (by rw [hzB₁]; exact hBb₁)
    have hb₂Omit : b₂ ∉ J := by
      intro hb₂J
      have hBne : B ≠ b₂ := by
        intro hEq
        rw [hEq] at hXB
        exact (mem_sdiff.mp hXB).2 hUb₂
      exact hJ hBsel hb₂J hBne hBb₂.1
    exact False.elim (hCoreImpossible {x, a, b₁, b₂} hCoreB (by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with hx | ha | hb₁ | hb₂
    · rw [hx]; exact mem_sdiff.mpr ⟨hUx, hxOmit⟩
    · rw [ha]; exact mem_sdiff.mpr ⟨hUa, haOmit⟩
    · rw [hb₁]; exact mem_sdiff.mpr ⟨hUb₁, by simpa [hzB₁] using hzJ⟩
    · rw [hb₂]; exact mem_sdiff.mpr ⟨hUb₂, hb₂Omit⟩))
  · have hBsel : B ∈ J := hParentSelected B (mem_sdiff.mp hXB).1
      (mem_sdiff.mp hXB).2 (by rw [hzB₂]; exact hBb₂)
    have hb₁Omit : b₁ ∉ J := by
      intro hb₁J
      have hBne : B ≠ b₁ := by
        intro hEq
        rw [hEq] at hXB
        exact (mem_sdiff.mp hXB).2 hUb₁
      exact hJ hBsel hb₁J hBne hBb₁.1
    exact False.elim (hCoreImpossible {x, a, b₁, b₂} hCoreB (by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with hx | ha | hb₁ | hb₂
    · rw [hx]; exact mem_sdiff.mpr ⟨hUx, hxOmit⟩
    · rw [ha]; exact mem_sdiff.mpr ⟨hUa, haOmit⟩
    · rw [hb₁]; exact mem_sdiff.mpr ⟨hUb₁, hb₁Omit⟩
    · rw [hb₂]; exact mem_sdiff.mpr ⟨hUb₂, by simpa [hzB₂] using hzJ⟩))
  · have hCsel : C ∈ J := hParentSelected C (mem_sdiff.mp hXC).1
      (mem_sdiff.mp hXC).2 (by rw [hzC₁]; exact hCc₁)
    have hc₂Omit : c₂ ∉ J := by
      intro hc₂J
      have hCne : C ≠ c₂ := by
        intro hEq
        rw [hEq] at hXC
        exact (mem_sdiff.mp hXC).2 hUc₂
      exact hJ hCsel hc₂J hCne hCc₂.1
    exact False.elim (hCoreImpossible {x, a, c₁, c₂} hCoreC (by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with hx | ha | hc₁ | hc₂
    · rw [hx]; exact mem_sdiff.mpr ⟨hUx, hxOmit⟩
    · rw [ha]; exact mem_sdiff.mpr ⟨hUa, haOmit⟩
    · rw [hc₁]; exact mem_sdiff.mpr ⟨hUc₁, by simpa [hzC₁] using hzJ⟩
    · rw [hc₂]; exact mem_sdiff.mpr ⟨hUc₂, hc₂Omit⟩))
  · have hCsel : C ∈ J := hParentSelected C (mem_sdiff.mp hXC).1
      (mem_sdiff.mp hXC).2 (by rw [hzC₂]; exact hCc₂)
    have hc₁Omit : c₁ ∉ J := by
      intro hc₁J
      have hCne : C ≠ c₁ := by
        intro hEq
        rw [hEq] at hXC
        exact (mem_sdiff.mp hXC).2 hUc₁
      exact hJ hCsel hc₁J hCne hCc₁.1
    exact False.elim (hCoreImpossible {x, a, c₁, c₂} hCoreC (by
    intro y hy
    simp only [mem_insert, mem_singleton] at hy
    rcases hy with hx | ha | hc₁ | hc₂
    · rw [hx]; exact mem_sdiff.mpr ⟨hUx, hxOmit⟩
    · rw [ha]; exact mem_sdiff.mpr ⟨hUa, haOmit⟩
    · rw [hc₁]; exact mem_sdiff.mpr ⟨hUc₁, hc₁Omit⟩
    · rw [hc₂]; exact mem_sdiff.mpr ⟨hUc₂, by simpa [hzC₂] using hzJ⟩))

#print axioms zero_pair_k5_pairing_omits_single_leaf

end Erdos151.Order67.ThirteenHighThirteen
