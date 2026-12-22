import Order67PEmptyFourMixedMatching

/-! The four-leaf case is inconsistent once the selected rows have grade nine. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem noP_four_mixed_four_rows_impossible
    {G : SimpleGraph (Fin 67)} {H U Q F T : Finset (Fin 67)}
    (hCover : H = U ∪ Q ∪ F) (hT : T ⊆ F) (hTI : G.IsIndepSet T)
    (hF5 : F.card = 5) (hT4 : 4 ≤ T.card)
    (hInactive : ∀ x ∈ T, ∀ y ∈ U, ¬ G.Adj x y)
    {w : Fin 67 → Fin 67}
    (hw : ∀ p ∈ Q, w p ∈ T ∧ Bare G p (w p))
    (hRow : ∀ p ∈ Q, ∀ x ∈ F, Bare G p x → x = w p)
    (hQpos : Q.Nonempty)
    (hTerminal : ∀ p ∈ Q, ∃ C ⊆ F, C.card = 3 ∧
      G.IsIndepSet C ∧ (∀ x ∈ C, ¬ G.Adj p x) ∧
      (∀ x ∈ C, 0 < bareContacts G H x) ∧
      2 ≤ bareContacts G ((U ∪ {p}) ∪ C) (w p)) : False := by
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨z,hz₁,hz₂⟩ => h.2 ⟨z,hz₂,hz₁⟩⟩
  have hFind (p : Fin 67) (hp : p ∈ Q) (C : Finset (Fin 67)) (hCF : C ⊆ F)
      (hCut : 2 ≤ bareContacts G ((U ∪ {p}) ∪ C) (w p)) :
      ∃ z ∈ F \ T, z ∈ C ∧ Bare G (w p) z := by
    by_contra! hn
    have hSub : ((U ∪ {p}) ∪ C).filter (Bare G (w p)) ⊆ {p} := by
      intro x hx
      obtain ⟨hxc,hb⟩ := mem_filter.mp hx
      rcases mem_union.mp hxc with hx | hx
      · rcases mem_union.mp hx with hU | hxP
        · exact (hInactive (w p) (hw p hp).1 x hU hb.1).elim
        · exact hxP
      · by_cases hxt : x ∈ T
        · exact (hTI (hw p hp).1 hxt hb.1.ne hb.1).elim
        · exact (hn x (mem_sdiff.mpr ⟨hCF hx,hxt⟩) hx hb).elim
    have hh := card_le_card hSub
    rw [card_singleton] at hh
    change bareContacts G ((U ∪ {p}) ∪ C) (w p) ≤ 1 at hh
    omega
  obtain ⟨p,hp⟩ := hQpos
  obtain ⟨C,hCF,hC3,hCI,_,hPositive,hCut⟩ := hTerminal p hp
  obtain ⟨z,hzF,hzC,_⟩ := hFind p hp C hCF hCut
  have hRem : F \ T ⊆ {z} := by
    have hPart := card_sdiff_add_card_eq_card hT
    have hi : ({z} : Finset (Fin 67)) ⊆ F \ T := singleton_subset_iff.mpr hzF
    have he := eq_of_subset_of_card_le hi (by rw [card_singleton]; omega)
    exact he.symm.subset
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (C.erase z).card by rw [card_erase_of_mem hzC,hC3]; decide)
  obtain ⟨hxz,hxC⟩ := mem_erase.mp hx
  have hxT : x ∈ T := by
    by_contra hn
    exact hxz (mem_singleton.mp (hRem (mem_sdiff.mpr ⟨hCF hxC,hn⟩)))
  have hZero : (H.filter (Bare G x)) ⊆ ∅ := by
    intro y hy
    obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
    rw [hCover] at hyH
    exfalso
    rcases mem_union.mp hyH with hy | hyF
    · rcases mem_union.mp hy with hyU | hyQ
      · exact hInactive x hxT y hyU hxy.1
      · have he := hRow y hyQ x (hCF hxC) (hSym hxy)
        obtain ⟨D,hDF,_,_,_,_,hDcut⟩ := hTerminal y hyQ
        obtain ⟨a,ha,_,hAdj⟩ := hFind y hyQ D hDF hDcut
        have haz := mem_singleton.mp (hRem ha)
        exact hCI hxC hzC hxz (he.symm ▸ haz ▸ hAdj.1)
    · by_cases hyT : y ∈ T
      · exact hTI hxT hyT hxy.1.ne hxy.1
      · have hyz := mem_singleton.mp (hRem (mem_sdiff.mpr ⟨hyF,hyT⟩))
        exact hCI hxC hzC hxz (hyz ▸ hxy.1)
  have hh := card_le_card hZero
  rw [card_empty] at hh
  exact (Nat.not_lt_of_ge hh) (hPositive x hxC)

#print axioms noP_four_mixed_four_rows_impossible
end Erdos151.Order67.ThirteenHighThirteen
