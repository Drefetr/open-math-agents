import Order67PEmptyEightBareSinglesSixTargets

/-! A unique discard covers both centres, and each other discard covers two leaves. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph

open Classical in
theorem discarded_low_centres_and_leaves
    {G : SimpleGraph (Fin 67)} {C L M : Finset (Fin 67)} {q r : Fin 67}
    (hC : C.card = 3) (hL : L.card = 2) (hM : M.card = 2) (hLM : Disjoint L M)
    (hqr : q ≠ r) (hq : q ∉ L ∪ M) (hr : r ∉ L ∪ M)
    (hMeet : ∀ y ∈ insert q (insert r (L ∪ M)), 1 ≤ bareContacts G C y)
    (hLcap : ∀ x ∈ C, bareContacts G L x ≤ 1)
    (hMcap : ∀ x ∈ C, bareContacts G M x ≤ 1)
    (hMixed : ∀ x ∈ C, (Bare G x q ∨ Bare G x r) →
      ∀ y ∈ L ∪ M, ¬Bare G x y) :
    ∃ x ∈ C, Bare G x q ∧ Bare G x r ∧
      (∀ y ∈ C, y ≠ x → ∃ v ∈ L, Bare G y v ∧ ∃ w ∈ M, Bare G y w) := by
  let T := insert q (insert r (L ∪ M))
  have hT : T.card = 6 := by
    dsimp [T]
    rw [card_insert_of_notMem (by simp [hqr,hq]),card_insert_of_notMem hr,
      card_union_of_disjoint hLM,hL,hM]
  have hSum (x : Fin 67) :
      bareContacts G T x = (if Bare G x q then 1 else 0) + (if Bare G x r then 1 else 0) +
        bareContacts G L x + bareContacts G M x := by
    have hD : Disjoint (L.filter (Bare G x)) (M.filter (Bare G x)) :=
      hLM.mono (filter_subset _ _) (filter_subset _ _)
    have hq' : q ∉ insert r (L ∪ M) := by simp [hqr,hq]
    have hq'' : q ∉ (insert r (L ∪ M)).filter (Bare G x) := fun h => hq' (mem_filter.mp h).1
    have hr' : r ∉ (L ∪ M).filter (Bare G x) := fun h => hr (mem_filter.mp h).1
    unfold bareContacts
    change ((insert q (insert r (L ∪ M))).filter (Bare G x)).card = _
    rw [filter_insert]
    by_cases h1 : Bare G x q
    · rw [if_pos h1,card_insert_of_notMem hq'',filter_insert]
      by_cases h2 : Bare G x r
      · rw [if_pos h2,card_insert_of_notMem hr',filter_union,card_union_of_disjoint hD]
        simp only [h1,h2,if_true,if_false] <;> omega
      · rw [if_neg h2,filter_union,card_union_of_disjoint hD]
        simp only [h1,h2,if_true,if_false] <;> omega
    · rw [if_neg h1,filter_insert]
      by_cases h2 : Bare G x r
      · rw [if_pos h2,card_insert_of_notMem hr',filter_union,card_union_of_disjoint hD]
        simp only [h1,h2,if_true,if_false] <;> omega
      · rw [if_neg h2,filter_union,card_union_of_disjoint hD]
        simp only [h1,h2,if_true,if_false] <;> omega
  have hZero (x : Fin 67) (hx : x ∈ C) (h : Bare G x q ∨ Bare G x r) :
      bareContacts G L x = 0 ∧ bareContacts G M x = 0 := by
    have hl : L.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      hMixed x hx h z (mem_union.mpr (Or.inl (mem_filter.mp hz).1)) (mem_filter.mp hz).2
    have hm : M.filter (Bare G x) = ∅ := eq_empty_iff_forall_notMem.mpr fun z hz =>
      hMixed x hx h z (mem_union.mpr (Or.inr (mem_filter.mp hz).1)) (mem_filter.mp hz).2
    simp [bareContacts,hl,hm]
  have hCap (x : Fin 67) (hx : x ∈ C) : bareContacts G T x ≤ 2 := by
    rw [hSum]
    by_cases h1 : Bare G x q <;> by_cases h2 : Bare G x r <;> simp only [h1,h2,if_true,if_false]
    · obtain ⟨hl,hm⟩ := hZero x hx (Or.inl h1); omega
    · obtain ⟨hl,hm⟩ := hZero x hx (Or.inl h1); omega
    · obtain ⟨hl,hm⟩ := hZero x hx (Or.inr h2); omega
    · have := hLcap x hx; have := hMcap x hx; omega
  obtain ⟨hOne,hTwo⟩ := six_targets_three_discards_exact hT hC hMeet hCap
  have hqMem : q ∈ T := mem_insert_self _ _
  have hqOne := hOne q hqMem
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < bareContacts G C q by omega)
  obtain ⟨hxC,hqx⟩ := mem_filter.mp hx
  have hSym {s t : Fin 67} (h : Bare G s t) : Bare G t s :=
    ⟨h.1.symm,fun ⟨z,hzt,hzs⟩ => h.2 ⟨z,hzs,hzt⟩⟩
  have hxq := hSym hqx
  have hBoth (y : Fin 67) (hy : y ∈ C) (h : Bare G y q ∨ Bare G y r) :
      Bare G y q ∧ Bare G y r := by
    obtain ⟨hl,hm⟩ := hZero y hy h
    have hh := hTwo y hy
    rw [hSum,hl,hm] at hh
    by_cases h1 : Bare G y q <;> by_cases h2 : Bare G y r <;>
      simp_all
  refine ⟨x,hxC,hxq,(hBoth x hxC (Or.inl hxq)).2,?_⟩
  intro y hy hyx
  have hNo : ¬(Bare G y q ∨ Bare G y r) := by
    intro h
    have hyq := (hBoth y hy h).1
    have hSub : ({y,x} : Finset (Fin 67)) ⊆ C.filter (Bare G q) :=
      insert_subset (mem_filter.mpr ⟨hy,hSym hyq⟩) (singleton_subset_iff.mpr hx)
    have hh := card_le_card hSub
    rw [card_pair hyx] at hh
    change 2 ≤ bareContacts G C q at hh
    omega
  have hh := hTwo y hy
  rw [hSum,if_neg (fun h => hNo (Or.inl h)),if_neg (fun h => hNo (Or.inr h))] at hh
  have hl := hLcap y hy
  have hm := hMcap y hy
  obtain ⟨v,hv⟩ := card_pos.mp (show 0 < bareContacts G L y by omega)
  obtain ⟨w,hw⟩ := card_pos.mp (show 0 < bareContacts G M y by omega)
  exact ⟨v,(mem_filter.mp hv).1,(mem_filter.mp hv).2,w,(mem_filter.mp hw).1,(mem_filter.mp hw).2⟩

#print axioms discarded_low_centres_and_leaves
end Erdos151.Order67.ThirteenHighThirteen
