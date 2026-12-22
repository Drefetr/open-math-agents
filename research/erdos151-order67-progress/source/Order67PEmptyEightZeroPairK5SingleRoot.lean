import Order67PEmptyEightZeroPairK6FirstRows

/-! Single-leaf root: k=5 forces a forbidden DE crossing. -/
namespace Erdos151.Order67.ThirteenHighThirteen

open Finset SimpleGraph Classical
open ElevenHighThirteen (spokes)

private theorem single_root_leaf_has_no_H_contacts
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {z P : Fin 67}
    (hFiber : H.filter (Bare G z) = {P}) (hPJ : P ∉ J) :
    bareContacts G (J ∩ H) z = 0 := by
  unfold bareContacts
  have hEmpty : (J ∩ H).filter (Bare G z) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro y hy
    have hyS := (mem_filter.mp hy).1
    have hyJ := (mem_inter.mp hyS).1
    have hyH := (mem_inter.mp hyS).2
    have hyBare := (mem_filter.mp hy).2
    have hyEq : y = P := by
      have hf : y ∈ H.filter (Bare G z) := mem_filter.mpr ⟨hyH, hyBare⟩
      rw [hFiber] at hf
      simpa using hf
    exact hPJ (hyEq ▸ hyJ)
  rw [hEmpty]
  simp

theorem zero_pair_single_d_k5_terminal_impossible
    {G : SimpleGraph (Fin 67)} {H J U : Finset (Fin 67)}
    {d e a₁ a₂ b₁ b₂ c₁ c₂ A B C D E : Fin 67}
    (hU : U = H.filter (fun z => spokes G H z = 8))
    (hUcard : U.card = 8)
    (hUprofile : U = {d, e, a₁, a₂, b₁, b₂, c₁, c₂})
    (hXprofile : H \ U = {A, B, C, D, E})
    (hHubNodup : ([d, e, a₁, a₂, b₁, b₂, c₁, c₂] : List (Fin 67)).Nodup)
    (hCenterNodup : ([A, B, C, D, E] : List (Fin 67)).Nodup)
    (hDsel : D ∈ J) (hDout : D ∉ U) (hdOmit : d ∉ J)
    (hdD : Bare G D d) (hEe : Bare G E e) (hDE : ¬ Bare G D E)
    (hA₁ : Bare G A a₁) (hA₂ : Bare G A a₂)
    (hB₁ : Bare G B b₁) (hB₂ : Bare G B b₂)
    (hC₁ : Bare G C c₁) (hC₂ : Bare G C c₂)
    (hLeafA₁ : H.filter (Bare G a₁) = {A}) (hLeafA₂ : H.filter (Bare G a₂) = {A})
    (hLeafB₁ : H.filter (Bare G b₁) = {B}) (hLeafB₂ : H.filter (Bare G b₂) = {B})
    (hLeafC₁ : H.filter (Bare G c₁) = {C}) (hLeafC₂ : H.filter (Bare G c₂) = {C})
    (hDFiber : U.filter (Bare G D) = {d}) (hEFiber : U.filter (Bare G E) = {e})
    (hAcontacts : bareContacts G H A = 2)
    (hBcontacts : bareContacts G H B = 2)
    (hCcontacts : bareContacts G H C = 2)
    (hJ : G.IsIndepSet J) (hJH : (J ∩ H).card = 7)
    (hk5 : (J ∩ U).card = 5)
    (hSlack : (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ (H \ J).erase d,
        (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) + 10 ≤
      2 * (J ∩ U).card) : False := by
  have hUsub : U ⊆ H := by rw [hU]; exact filter_subset _ _
  have hSdiffCard : ((J ∩ H) \ U).card = 2 := by
    have hInt : (J ∩ H) ∩ U = J ∩ U := by
      ext y
      simp only [mem_inter]
      constructor
      · rintro ⟨⟨hyJ, hyH⟩, hyU⟩
        exact ⟨hyJ, hyU⟩
      · rintro ⟨hyJ, hyU⟩
        exact ⟨⟨hyJ, hUsub hyU⟩, hyU⟩
    have hs := card_sdiff_add_card_inter (J ∩ H) U
    rw [hInt, hJH, hk5] at hs
    omega
  have hDX : D ∈ H \ U := by rw [hXprofile]; simp
  have hDH : D ∈ H := (mem_sdiff.mp hDX).1
  have hDselH : D ∈ J ∩ H := mem_inter.mpr ⟨hDsel, hDH⟩
  have hNotSingleton : ¬ (J ∩ H) \ U ⊆ {D} := by
    intro hs
    have hle := card_le_card hs
    rw [hSdiffCard] at hle
    simp at hle
  have hExistsQ : ∃ Q, Q ∈ (J ∩ H) \ U ∧ Q ∉ ({D} : Finset (Fin 67)) :=
    Finset.not_subset.mp hNotSingleton
  let Q : Fin 67 := Classical.choose hExistsQ
  have hQspec := Classical.choose_spec hExistsQ
  have hQsel : Q ∈ (J ∩ H) \ U := hQspec.1
  have hQout : Q ∉ U := (mem_sdiff.mp hQsel).2
  have hQneD : Q ≠ D := by simpa [Q] using hQspec.2
  have hQin : Q ∈ J ∩ H := (mem_sdiff.mp hQsel).1
  have hQH : Q ∈ H := (mem_inter.mp hQin).2
  have hQcase : Q = A ∨ Q = B ∨ Q = C ∨ Q = D ∨ Q = E := by
    have hmem : Q ∈ ({A, B, C, D, E} : Finset (Fin 67)) := by
      have : Q ∈ H \ U := mem_sdiff.mpr ⟨hQH, hQout⟩
      rw [hXprofile] at this
      exact this
    simpa only [mem_insert, mem_singleton] using hmem
  have hOutsideEq : (J ∩ H) \ U = {D, Q} := by
    have hSub : ({D, Q} : Finset (Fin 67)) ⊆ (J ∩ H) \ U := by
      intro y hy
      simp only [mem_insert, mem_singleton] at hy
      rcases hy with rfl | rfl
      · exact mem_sdiff.mpr ⟨hDselH, hDout⟩
      · exact mem_sdiff.mpr ⟨hQin, hQout⟩
    have hCard : ({D, Q} : Finset (Fin 67)).card = 2 := by simp [hQneD.symm]
    have hRev : (J ∩ H) \ U ⊆ {D, Q} := by
      intro y hy
      by_contra hyPair
      have hThree : insert y {D, Q} ⊆ (J ∩ H) \ U := by
        intro z hz
        simp only [mem_insert, mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hy
        · exact hSub (by simp)
        · exact hSub (by simp)
      have hThreeCard : (insert y {D, Q} : Finset (Fin 67)).card = 3 := by simp [hyPair, hCard]
      have hle := card_le_card hThree
      rw [hThreeCard, hSdiffCard] at hle
      omega
    exact subset_antisymm hRev hSub
  let W := (H \ J).erase d
  let shortage (y : Fin 67) := 2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0)
  have hShortSum : (∑ y ∈ W, shortage y) = 0 := by
    have hs := hSlack
    rw [hk5] at hs
    change (∑ y ∈ J ∩ H, (7 - spokes G H y)) + bareRemainingExcess G H J d +
      (∑ y ∈ W, shortage y) + 10 ≤ 10 at hs
    omega
  have hNoShort (y : Fin 67) (hy : y ∈ W) : shortage y = 0 := by
    have hle := Finset.single_le_sum (fun z hz => Nat.zero_le (shortage z)) hy
    rw [hShortSum] at hle
    omega
  have hOmitCard : (U \ J).card = 3 := by
    have hs := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hs
    change (U \ J).card + (J ∩ U).card = U.card at hs
    rw [hUcard, hk5] at hs
    omega
  have hdU : d ∈ U := by rw [hUprofile]; simp
  have heU : e ∈ U := by rw [hUprofile]; simp
  have hde : d ≠ e := by
    intro h
    have hn := hHubNodup
    simp [h] at hn
  have hDneE : D ≠ E := by
    intro h
    have hn := hCenterNodup
    simp [h] at hn
  have hHof (p : Fin 67) (hp : p ∈ ({A, B, C, D, E} : Finset (Fin 67))) : p ∈ H := by
    have hs : p ∈ H \ U := by rw [← hXprofile]; exact hp
    exact (mem_sdiff.mp hs).1
  have hEout : E ∉ U := by
    intro h
    have hs : E ∈ H \ U := mem_sdiff.mpr ⟨hHof E (by simp), h⟩
    rw [hXprofile] at hs
    have hn := hCenterNodup
    simp at hn
    exact hn.2.2.2.2.1 hs
  have hEJwhenQnotE (hQE : Q ≠ E) : E ∉ J := by
    intro hEJ
    have hEs : E ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hEJ, hHof E (by simp)⟩, hEout⟩
    rw [hOutsideEq] at hEs
    simp only [mem_insert, mem_singleton] at hEs
    rcases hEs with h | h
    · exact hDneE h.symm
    · exact hQE h.symm
  have hEcontactBound (hQ : Q = A ∨ Q = B ∨ Q = C) : bareContacts G (J ∩ H) E ≤ 1 := by
    have hEJ := hEJwhenQnotE (by
      rcases hQ with h | h | h
      · intro heq; exact (by
          have hn := hCenterNodup
          simp at hn
          exact hn.1 heq)
      · intro heq; have hn := hCenterNodup; simp at hn; exact hn.2.1 heq
      · intro heq; have hn := hCenterNodup; simp at hn; exact hn.2.2.1 heq)
    have hSub : (J ∩ H).filter (Bare G E) ⊆ {e} := by
      intro y hy
      have hyS := (mem_filter.mp hy).1
      have hyBare := (mem_filter.mp hy).2
      by_cases hyU : y ∈ U
      · have heq : y = e := by
          have hf : y ∈ U.filter (Bare G E) := mem_filter.mpr ⟨hyU, hyBare⟩
          rw [hEFiber] at hf
          simpa using hf
        simpa [heq]
      · have hOther : y = D ∨ y = Q := by
          have hys : y ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨hyS, hyU⟩
          rw [hOutsideEq] at hys
          simpa only [mem_insert, mem_singleton] using hys
        rcases hOther with hD | hQ
        · subst y
          exact False.elim (hDE (by
            exact ⟨(hDE).elim, (hDE).elim⟩))
        · subst y
          rcases hQ with hQA | hQB | hQC
          · have hNoEA : ¬ Bare G E A := by
              intro h
              have hA₃ : ({a₁, a₂, E} : Finset (Fin 67)) ⊆ H.filter (Bare G A) := by
                intro z hz
                simp only [mem_insert, mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact mem_filter.mpr ⟨hHof a₁ (by rw [← hXprofile]; simp [hUprofile]), hA₁⟩
                · exact mem_filter.mpr ⟨hHof a₂ (by rw [← hXprofile]; simp [hUprofile]), hA₂⟩
                · exact mem_filter.mpr ⟨hHof E (by simp), by
                    exact ⟨h.1.symm, by rintro ⟨w, hwA, hwE⟩; exact h.2 ⟨w, hwE, hwA⟩⟩⟩
              have hle := card_le_card hA₃
              rw [hAcontacts] at hle
              have hDistinct : ({a₁, a₂, E} : Finset (Fin 67)).card = 3 := by
                have hn := hHubNodup
                have hc := hCenterNodup
                simp at hn hc
                simp [hn.2.1.2.1, hc]
              rw [hDistinct] at hle
              omega
            exact False.elim (hNoEA hQ)
          · have hNoEB : ¬ Bare G E B := by
              intro h
              have hB₃ : ({b₁, b₂, E} : Finset (Fin 67)) ⊆ H.filter (Bare G B) := by
                intro z hz
                simp only [mem_insert, mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact mem_filter.mpr ⟨hHof b₁ (by rw [← hXprofile]; simp [hUprofile]), hB₁⟩
                · exact mem_filter.mpr ⟨hHof b₂ (by rw [← hXprofile]; simp [hUprofile]), hB₂⟩
                · exact mem_filter.mpr ⟨hHof E (by simp), by
                    exact ⟨h.1.symm, by rintro ⟨w, hwB, hwE⟩; exact h.2 ⟨w, hwE, hwB⟩⟩⟩
              have hle := card_le_card hB₃
              rw [hBcontacts] at hle
              have hn := hHubNodup
              have hc := hCenterNodup
              simp at hn hc
              have hDistinct : ({b₁, b₂, E} : Finset (Fin 67)).card = 3 := by simp [hn.2.2.2.1, hc]
              rw [hDistinct] at hle
              omega
            exact False.elim (hNoEB hQ)
          · have hNoEC : ¬ Bare G E C := by
              intro h
              have hC₃ : ({c₁, c₂, E} : Finset (Fin 67)) ⊆ H.filter (Bare G C) := by
                intro z hz
                simp only [mem_insert, mem_insert, mem_singleton] at hz
                rcases hz with rfl | rfl | rfl
                · exact mem_filter.mpr ⟨hHof c₁ (by rw [← hXprofile]; simp [hUprofile]), hC₁⟩
                · exact mem_filter.mpr ⟨hHof c₂ (by rw [← hXprofile]; simp [hUprofile]), hC₂⟩
                · exact mem_filter.mpr ⟨hHof E (by simp), by
                    exact ⟨h.1.symm, by rintro ⟨w, hwC, hwE⟩; exact h.2 ⟨w, hwE, hwC⟩⟩⟩
              have hle := card_le_card hC₃
              rw [hCcontacts] at hle
              have hn := hHubNodup
              have hc := hCenterNodup
              simp at hn hc
              have hDistinct : ({c₁, c₂, E} : Finset (Fin 67)).card = 3 := by simp [hn.2.2.2.2.2, hc]
              rw [hDistinct] at hle
              omega
            exact False.elim (hNoEC hQ)
    have hCard := card_le_card hSub
    change ((J ∩ H).filter (Bare G E)).card ≤ ({e} : Finset (Fin 67)).card at hCard
    simpa using hCard
  have hOmitCard3 : (U \ J).card = 3 := by
    have hs := card_sdiff_add_card_inter U J
    rw [inter_comm U J] at hs
    change (U \ J).card + (J ∩ U).card = U.card at hs
    rw [hUcard, hk5] at hs
    omega
  rcases hQcase with hQA | hQB | hQC | hQD | hQE
  · have hPsel : A ∈ J := by simpa [hQA] using (mem_inter.mp hQin).1
    have hp₁O : a₁ ∉ J := by intro h; exact hJ hPsel h hA₁.1.symm
    have hp₂O : a₂ ∉ J := by intro h; exact hJ hPsel h hA₂.1.symm
    have heSelected : e ∈ J := by
      by_contra heO
      have hSub : ({d, a₁, a₂, e} : Finset (Fin 67)) ⊆ U \ J := by
        intro y hy
        simp only [mem_insert, mem_insert, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, hdOmit⟩
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, hp₁O⟩
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, hp₂O⟩
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, heO⟩
      have h4card : ({d, a₁, a₂, e} : Finset (Fin 67)).card = 4 := by
        have hn := hHubNodup
        simp at hn
        simp [hn]
      have hle := card_le_card hSub
      rw [h4card, hOmitCard3] at hle
      omega
    have hEJ := hEJwhenQnotE (by
      intro heq
      have hn := hCenterNodup
      simp at hn
      exact hn.1 heq)
    have hEbound := hEcontactBound (Or.inl hQA)
    have hEneD : E ≠ d := by
      intro h
      subst E
      exact (mem_sdiff.mp (by rw [hXprofile]; simp)).2 (by simpa [hU] using hdU)
    have hEW : E ∈ W := mem_erase.mpr ⟨hEneD, mem_sdiff.mpr ⟨(mem_sdiff.mp (by rw [hXprofile]; simp)).1, hEJ⟩⟩
    have hEshort : shortage E ≥ 1 := by
      have hEnotU : E ∉ U := by simpa [hU] using (mem_sdiff.mp (by rw [hXprofile]; simp)).2
      simp [shortage, hEnotU, hEbound]
    omega
  · have hPsel : B ∈ J := by simpa [hQB] using (mem_inter.mp hQin).1
    have hp₁O : b₁ ∉ J := by intro h; exact hJ hPsel h hB₁.1.symm
    have hp₂O : b₂ ∉ J := by intro h; exact hJ hPsel h hB₂.1.symm
    have heSelected : e ∈ J := by
      by_contra heO
      have hSub : ({d, b₁, b₂, e} : Finset (Fin 67)) ⊆ U \ J := by
        intro y hy; simp only [mem_insert, mem_insert, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, hdOmit⟩
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, hp₁O⟩
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, hp₂O⟩
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, heO⟩
      have h4card : ({d, b₁, b₂, e} : Finset (Fin 67)).card = 4 := by have hn := hHubNodup; simp at hn; simp [hn]
      have hle := card_le_card hSub; rw [h4card, hOmitCard3] at hle; omega
    have hEJ := hEJwhenQnotE (by intro heq; have hn := hCenterNodup; simp at hn; exact hn.2.1 heq)
    have hEbound := hEcontactBound (Or.inr (Or.inl hQB))
    have hEneD : E ≠ d := by intro h; subst E; exact (mem_sdiff.mp (by rw [hXprofile]; simp)).2 (by simpa [hU] using hdU)
    have hEW : E ∈ W := mem_erase.mpr ⟨hEneD, mem_sdiff.mpr ⟨(mem_sdiff.mp (by rw [hXprofile]; simp)).1, hEJ⟩⟩
    have hEshort : shortage E ≥ 1 := by have hEnotU : E ∉ U := by simpa [hU] using (mem_sdiff.mp (by rw [hXprofile]; simp)).2; simp [shortage,hEnotU,hEbound]
    omega
  · have hPsel : C ∈ J := by simpa [hQC] using (mem_inter.mp hQin).1
    have hp₁O : c₁ ∉ J := by intro h; exact hJ hPsel h hC₁.1.symm
    have hp₂O : c₂ ∉ J := by intro h; exact hJ hPsel h hC₂.1.symm
    have heSelected : e ∈ J := by
      by_contra heO
      have hSub : ({d, c₁, c₂, e} : Finset (Fin 67)) ⊆ U \ J := by
        intro y hy; simp only [mem_insert, mem_insert, mem_insert, mem_singleton] at hy
        rcases hy with rfl | rfl | rfl | rfl
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, hdOmit⟩
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, hp₁O⟩
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, hp₂O⟩
        · exact mem_sdiff.mpr ⟨by rw [hUprofile]; simp, heO⟩
      have h4card : ({d, c₁, c₂, e} : Finset (Fin 67)).card = 4 := by have hn := hHubNodup; simp at hn; simp [hn]
      have hle := card_le_card hSub; rw [h4card, hOmitCard3] at hle; omega
    have hEJ := hEJwhenQnotE (by intro heq; have hn := hCenterNodup; simp at hn; exact hn.2.2.1 heq)
    have hEbound := hEcontactBound (Or.inr (Or.inr hQC))
    have hEneD : E ≠ d := by intro h; subst E; exact (mem_sdiff.mp (by rw [hXprofile]; simp)).2 (by simpa [hU] using hdU)
    have hEW : E ∈ W := mem_erase.mpr ⟨hEneD, mem_sdiff.mpr ⟨(mem_sdiff.mp (by rw [hXprofile]; simp)).1, hEJ⟩⟩
    have hEshort : shortage E ≥ 1 := by have hEnotU : E ∉ U := by simpa [hU] using (mem_sdiff.mp (by rw [hXprofile]; simp)).2; simp [shortage,hEnotU,hEbound]
    omega
  · exact hQneD hQD
  · have hEsel : E ∈ J := by simpa [hQE] using (mem_inter.mp hQin).1
    have heOmit : e ∉ J := by intro heJ; exact hJ hEsel heJ hEe.1.symm
    have hNotDE : ¬ (U \ J ⊆ {d, e}) := by
      intro hs
      have hle := card_le_card hs
      have hdeCard : ({d, e} : Finset (Fin 67)).card = 2 := by simp [hde]
      rw [hOmitCard3, hdeCard] at hle
      omega
    obtain ⟨z, hzOmit, hzNot⟩ := Finset.not_subset.mp hNotDE
    have hzU : z ∈ U := (mem_sdiff.mp hzOmit).1
    have hzJ : z ∉ J := (mem_sdiff.mp hzOmit).2
    have hzNeD : z ≠ d := by intro h; apply hzNot; rw [h]; simp
    have hzNee : z ≠ e := by intro h; apply hzNot; rw [h]; simp
    have hzCases : z = a₁ ∨ z = a₂ ∨ z = b₁ ∨ z = b₂ ∨ z = c₁ ∨ z = c₂ := by
      rw [hU, hUprofile] at hzU
      simp only [mem_insert, mem_singleton] at hzU
      rcases hzU with h | h | h | h | h | h | h | h
      · exact False.elim (hzNeD h)
      · exact False.elim (hzNee h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
    have hzParentOmitted : ∀ {P : Fin 67}, P = A ∨ P = B ∨ P = C → P ∉ J := by
      intro P hp
      intro hPJ
      have hPS : P ∈ (J ∩ H) \ U := mem_sdiff.mpr ⟨mem_inter.mpr ⟨hPJ, (mem_sdiff.mp (by rw [hXprofile]; simp [hp])).1⟩,
        (mem_sdiff.mp (by rw [hXprofile]; simp [hp])).2⟩
      rw [hOutsideEq] at hPS
      simp only [mem_insert, mem_singleton] at hPS
      rcases hPS with h | h
      · have hn := hCenterNodup; simp at hn
        rcases hp with hp | hp | hp
        · exact hn.1 (h.symm)
        · exact hn.2.1 h.symm
        · exact hn.2.2.1 h.symm
      · have hn := hCenterNodup; simp at hn
        rcases hp with hp | hp | hp
        · exact hn.1 (h.symm)
        · exact hn.2.1 h.symm
        · exact hn.2.2.1 h.symm
    have hzContacts : bareContacts G (J ∩ H) z = 0 := by
      rcases hzCases with h | h | h | h | h | h
      · exact single_root_leaf_has_no_H_contacts (by simpa [h] using hLeafA₁)
          (hzParentOmitted (P := A) (Or.inl rfl))
      · exact single_root_leaf_has_no_H_contacts (by simpa [h] using hLeafA₂)
          (hzParentOmitted (P := A) (Or.inl rfl))
      · exact single_root_leaf_has_no_H_contacts (by simpa [h] using hLeafB₁)
          (hzParentOmitted (P := B) (Or.inr (Or.inl rfl)))
      · exact single_root_leaf_has_no_H_contacts (by simpa [h] using hLeafB₂)
          (hzParentOmitted (P := B) (Or.inr (Or.inl rfl)))
      · exact single_root_leaf_has_no_H_contacts (by simpa [h] using hLeafC₁)
          (hzParentOmitted (P := C) (Or.inr (Or.inr rfl)))
      · exact single_root_leaf_has_no_H_contacts (by simpa [h] using hLeafC₂)
          (hzParentOmitted (P := C) (Or.inr (Or.inr rfl)))
    have hzW : z ∈ W := mem_erase.mpr ⟨hzNeD, mem_sdiff.mpr ⟨(mem_inter.mp (mem_filter.mp hzU).1).2, hzJ⟩⟩
    have hzShort : shortage z = 1 := by simp [shortage, hzU, hzContacts]
    have hzZero := hNoShort z hzW
    omega

#print axioms zero_pair_single_d_k5_terminal_impossible

end Erdos151.Order67.ThirteenHighThirteen
