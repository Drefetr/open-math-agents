import Order67ThirteenHighTenRootedImpureSpokes

/-! A three-high-contact spoke meets both outside highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open scoped Classical

theorem ten_rooted_three_high_contacts_cover_outside
    {G : SimpleGraph (Fin 67)} {H P : Finset (Fin 67)} {x y : Fin 67}
    (hH : H.card = 13) (hP : P.card = 10) (hPH : P ⊆ H)
    (hxH : x ∈ H) (hxP : x ∉ P) (hInd : G.IsIndepSet P)
    (hy : y ∈ P) (hThree : bareContacts G H y = 3) :
    ∀ q ∈ H \ insert x P, Bare G y q := by
  let Q := H \ insert x P
  have hSub : insert x P ⊆ H := insert_subset hxH hPH
  have hInsert : (insert x P).card = 11 := by rw [card_insert_of_notMem hxP,hP]
  have hQ : Q.card = 2 := by
    change (H \ insert x P).card = 2
    rw [card_sdiff_of_subset hSub,hH,hInsert]
  have hxQ : x ∉ Q := by simp [Q]
  have hTarget : (insert x Q).card = 3 := by rw [card_insert_of_notMem hxQ,hQ]
  have hContain : H.filter (Bare G y) ⊆ insert x Q := by
    intro v hv
    obtain ⟨hvH,hBare⟩ := mem_filter.mp hv
    by_cases hvx : v = x
    · exact mem_insert.mpr (Or.inl hvx)
    · have hvP : v ∉ P := fun hvP => hInd hy hvP hBare.1.ne hBare.1
      exact mem_insert.mpr (Or.inr (mem_sdiff.mpr ⟨hvH,fun hh => by
        rcases mem_insert.mp hh with he | hvP'
        · exact hvx he
        · exact hvP hvP'⟩))
  have hCard : (H.filter (Bare G y)).card = 3 := hThree
  have hEq : H.filter (Bare G y) = insert x Q :=
    eq_of_subset_of_card_le hContain (by rw [hCard,hTarget])
  intro q hq
  have hMem : q ∈ H.filter (Bare G y) := by
    rw [hEq]
    exact mem_insert_of_mem hq
  exact (mem_filter.mp hMem).2

theorem ten_rooted_impure_spokes_of_one_or_three_contacts
    {G : SimpleGraph (Fin 67)} {H P : Finset (Fin 67)} {x : Fin 67}
    (hH : H.card = 13) (hP : P.card = 10) (hPH : P ⊆ H)
    (hxH : x ∈ H) (hxP : x ∉ P) (hInd : G.IsIndepSet P)
    (hCenter : ∀ y ∈ P, Bare G y x)
    (hDegree : ∀ v ∈ H, G.degree v ≤ 13)
    (hHigh : ∀ v ∈ H, 6 ≤ bareDegree G v)
    (hTwo : ∀ q ∈ H \ insert x P, bareContacts G P q ≤ 2)
    (hShape : ∀ y ∈ P,
      ((∀ z, z ∉ H → G.Adj y z → Bare G y z) ∧
        ∃ z, G.Adj y z ∧ ¬ Bare G y z) ∨ bareContacts G H y = 3) : False := by
  apply ten_rooted_impure_spokes_impossible hH hP hPH hxH hxP hInd hCenter hDegree hHigh hTwo
  intro y hy
  rcases hShape y hy with h | h
  · exact Or.inl h
  · exact Or.inr (ten_rooted_three_high_contacts_cover_outside hH hP hPH hxH hxP hInd hy h)

#print axioms ten_rooted_three_high_contacts_cover_outside
#print axioms ten_rooted_impure_spokes_of_one_or_three_contacts
end Erdos151.Order67
