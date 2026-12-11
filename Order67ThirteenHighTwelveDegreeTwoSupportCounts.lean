import Order67ThirteenHighTwelveDegreeTwoCycleEncoding

/-! Independent-set cardinality bounds for labelled path segments and cycles. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset

private theorem segment_width {n a b : ℕ} (S : Finset (Fin n))
    (hRange : ∀ i ∈ S, a ≤ i.val ∧ i.val < b)
    (hNoStep : ∀ i ∈ S, ∀ j ∈ S, j.val ≠ i.val + 1) :
    S.card ≤ (b - a + 1) / 2 := by
  let f (i : Fin n) := (i.val - a) / 2
  have hInj : Set.InjOn f (S : Set (Fin n)) := by
    intro i hi j hj hEq
    have hiB := hRange i hi
    have hjB := hRange j hj
    have hij := hNoStep i hi j hj
    have hji := hNoStep j hj i hi
    change (i.val - a) / 2 = (j.val - a) / 2 at hEq
    apply Fin.ext
    omega
  have hSub : S.image f ⊆ range ((b - a + 1) / 2) := by
    intro v hv
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hv
    have h := hRange i hi
    apply mem_range.mpr
    change (i.val - a) / 2 < _
    omega
  have h := card_le_card hSub
  rwa [card_image_of_injOn hInj,card_range] at h

theorem path_width {n : ℕ} (S : Finset (Fin n))
    (hNoStep : ∀ i ∈ S, ∀ j ∈ S, j.val ≠ i.val + 1) : S.card ≤ (n + 1) / 2 := by
  simpa using segment_width (a := 0) (b := n) S (fun i _ => ⟨Nat.zero_le _,i.isLt⟩) hNoStep

theorem path_width_omitting {n : ℕ} (S : Finset (Fin n)) (p : Fin n) (hp : p ∉ S)
    (hNoStep : ∀ i ∈ S, ∀ j ∈ S, j.val ≠ i.val + 1) :
    S.card ≤ (p.val + 1) / 2 + (n - p.val) / 2 := by
  let L := S.filter (fun i => i.val < p.val)
  let R := S.filter (fun i => p.val < i.val)
  have hCover : L ∪ R = S := by
    ext x
    simp only [L,R,mem_union,mem_filter]
    constructor
    · exact fun h => h.elim And.left And.left
    · intro hx
      have hne : x.val ≠ p.val := fun he => hp (Fin.ext he ▸ hx)
      rcases (show x.val < p.val ∨ p.val < x.val by omega) with h | h
      · exact Or.inl ⟨hx,h⟩
      · exact Or.inr ⟨hx,h⟩
  have hDisj : Disjoint L R := Finset.disjoint_left.mpr fun x hx hy => by
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    omega
  have hL := segment_width (a := 0) (b := p.val) L
    (fun x hx => ⟨Nat.zero_le _,(mem_filter.mp hx).2⟩)
    (fun x hx y hy => hNoStep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  have hR := segment_width (a := p.val + 1) (b := n) R
    (fun x hx => ⟨(mem_filter.mp hx).2,x.isLt⟩)
    (fun x hx y hy => hNoStep x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
  have hCard : S.card = L.card + R.card := by rw [← card_union_of_disjoint hDisj,hCover]
  have hN := p.isLt
  omega

theorem cycle_width {n : ℕ} (hn : 0 < n) (S : Finset (Fin n))
    (hNoStep : ∀ i ∈ S, ∀ j ∈ S, j.val ≠ i.val + 1)
    (hNoWrap : ∀ i ∈ S, ∀ j ∈ S, ¬ (i.val + 1 = n ∧ j.val = 0)) : S.card ≤ n / 2 := by
  let f (i : Fin n) : Fin n := if h : i.val + 1 < n then ⟨i.val + 1,h⟩ else ⟨0,hn⟩
  have hF : Function.Injective f := by
    intro i j hF
    have he := congrArg Fin.val hF
    apply Fin.ext
    by_cases hi : i.val + 1 < n <;> by_cases hj : j.val + 1 < n <;> simp [f,hi,hj] at he <;> omega
  have hDisj : Disjoint S (S.image f) := Finset.disjoint_left.mpr fun j hj hjImage => by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hjImage
    by_cases h : i.val + 1 < n
    · exact hNoStep i hi (f i) hj (by simp [f,h])
    · exact hNoWrap i hi (f i) hj ⟨by have := i.isLt; omega,by simp [f,h]⟩
  have h := card_le_univ (S ∪ S.image f)
  rw [card_union_of_disjoint hDisj,card_image_of_injective _ hF,Fintype.card_fin] at h
  omega

#print axioms path_width_omitting
#print axioms cycle_width
end Erdos151.Order67.RankTwelveCrossing
