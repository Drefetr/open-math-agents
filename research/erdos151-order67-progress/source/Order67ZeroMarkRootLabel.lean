import Order67HighLabelProjection
import Mathlib.Logic.Equiv.Fintype

/-! Rooted relabeling for the zero-mark degree-five census. -/

namespace Erdos151.Order67

open Finset SimpleGraph

private theorem perm_align_root {α : Type*} [DecidableEq α]
    (A B : Finset α) {x r : α} (hCard : B.card = A.card)
    (hx : x ∉ A) (hr : r ∉ B) :
    ∃ p : Equiv.Perm α, p r = x ∧ (∀ i, p i ∈ A ↔ i ∈ B) := by
  obtain ⟨s, hs⟩ := Equiv.Perm.exists_map_finset_eq B A hCard
  have hMem (i : α) : s i ∈ A ↔ i ∈ B := by
    rw [← hs]
    constructor
    · intro hi
      obtain ⟨j, hj, h⟩ := mem_map.mp hi
      exact s.injective h ▸ hj
    · intro hi
      exact mem_map.mpr ⟨i, hi, rfl⟩
  have hOutside : s r ∉ A := fun h => hr ((hMem r).mp h)
  let swap : Equiv.Perm α := Equiv.swap (s r) x
  have hSwap (i : α) : swap i ∈ A ↔ i ∈ A := by
    by_cases hir : i = s r
    · subst i
      simp [swap, hx, hOutside]
    · by_cases hix : i = x
      · subst i
        simp [swap, hx, hOutside]
      · rw [show swap i = i from Equiv.swap_apply_of_ne_of_ne hir hix]
  refine ⟨s.trans swap, by simp [swap], ?_⟩
  intro i
  exact (hSwap (s i)).trans (hMem i)

variable {n : Nat} {G : SimpleGraph (Fin n)}

/-- Any eligible grade ten can be label 13, with its five bare high
neighbors occupying labels 0 through 4. Its low spoke count is five. -/
theorem zero_mark_degree_five_root_label
    (H : Finset (Fin n)) (hH : H.card = 14) {x : Fin n} (hx : x ∈ H)
    (hTen : bareDegree G x = 10) (hHigh : bareContacts G H x ≤ 5)
    (hLow : bareContacts G (univ \ H) x ≤ 5) :
    ∃ e : Fin 14 ↪ Fin n, univ.map e = H ∧ e 13 = x ∧
      bareContacts G (univ \ H) (e 13) = 5 ∧
      ∀ i : Fin 14, Bare G (e 13) (e i) ↔ i.val < 5 := by
  classical
  let N := H.filter (Bare G x)
  have hWhole := bareContacts_partition (G := G) (I := univ) (H := H) x
  rw [univ_inter] at hWhole
  change bareContacts G (univ \ H) x + bareContacts G H x = bareDegree G x at hWhole
  have hNum : N.card = 5 := by
    change bareContacts G H x = 5
    omega
  have hSpokes : bareContacts G (univ \ H) x = 5 := by omega
  let f := (H.equivFinOfCardEq hH).symm
  let bareOld : Finset (Fin 14) := univ.filter fun i => (f i : Fin n) ∈ N
  let firstFive : Finset (Fin 14) := univ.filter fun i : Fin 14 => i.val < 5
  let r := f.symm ⟨x, hx⟩
  have hOld (i : Fin 14) : i ∈ bareOld ↔ Bare G x (f i) := by
    simp [bareOld, N]
  have hPreimage : bareOld.card = 5 := by
    let emb : Fin 14 ↪ Fin n := f.toEmbedding.trans (Function.Embedding.subtype (· ∈ H))
    have hMap : bareOld.map emb = N := by
      ext y
      constructor
      · intro hy
        obtain ⟨i, hi, rfl⟩ := mem_map.mp hy
        exact mem_filter.mpr ⟨(f i).prop, (hOld i).mp hi⟩
      · intro hy
        obtain ⟨hyH, hyB⟩ := mem_filter.mp hy
        let i := f.symm ⟨y, hyH⟩
        have hi : (f i : Fin n) = y := by simp [i]
        exact mem_map.mpr ⟨i, (hOld i).mpr (hi.symm ▸ hyB), hi⟩
    rw [← card_map emb, hMap, hNum]
  have hR : r ∉ bareOld := by
    intro h
    have hSelf := (hOld r).mp h
    have hAdj : G.Adj x x := by simpa only [r, Equiv.apply_symm_apply] using hSelf.1
    exact G.irrefl hAdj
  have hThirteen : (13 : Fin 14) ∉ firstFive := by decide
  have hCard : firstFive.card = bareOld.card := by rw [hPreimage]; decide
  obtain ⟨p, hp, hAlign⟩ := perm_align_root bareOld firstFive hCard hR hThirteen
  let e := (p.trans f).toEmbedding.trans (Function.Embedding.subtype (· ∈ H))
  have hRoot : e 13 = x := by
    change (f (p 13) : Fin n) = x
    simp [hp, r]
  have hMap : univ.map e = H := by
    ext y
    constructor
    · intro hy
      obtain ⟨i, _, rfl⟩ := mem_map.mp hy
      exact (f (p i)).prop
    · intro hy
      refine mem_map.mpr ⟨(p.trans f).symm ⟨y, hy⟩, mem_univ _, ?_⟩
      change ((p.trans f) ((p.trans f).symm ⟨y, hy⟩)).val = y
      simp
  refine ⟨e, hMap, hRoot, by simpa [hRoot] using hSpokes, ?_⟩
  intro i
  rw [hRoot]
  change Bare G x (f (p i)) ↔ i.val < 5
  exact ((hOld (p i)).symm.trans (hAlign i)).trans (by simp [firstFive])

end Erdos151.Order67
