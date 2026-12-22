import Order67ThirteenHighTwelveEightTenComponentIndex
import Order67ThirteenHighTwelveDegreeTwoSupportCounts

/-! A componentwise upper bound for support width in the actual bare high graph. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open TwelveHighUpper (eightTenHighs)

def componentWidthCap {k : ℕ} (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (p : Σ c : Fin k, Fin (size c)) (c : Fin k) : ℕ :=
  if cycle c then size c / 2
  else if c = p.1 then (p.2.val + 1) / 2 + (size c - p.2.val) / 2
  else (size c + 1) / 2

open Classical in
theorem eight_ten_component_width_cap
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {k : ℕ} (size : Fin k → ℕ) (cycle : Fin k → Bool)
    (e : (Σ c : Fin k, Fin (size c)) ≃ ↥(eightTenHighs G H))
    (hLen : ∀ c, cycle c = true → 4 ≤ size c)
    (hAdj : ∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c)))
    (p : Σ c : Fin k, Fin (size c)) :
    highSupportWidth (Bare G) (eightTenHighs G H) (e p).val ≤ ∑ c, componentWidthCap size cycle p c := by
  let P := eightTenHighs G H
  let f : (Σ c : Fin k, Fin (size c)) ↪ Fin 67 := e.toEmbedding.trans (Function.Embedding.subtype (· ∈ P))
  unfold highSupportWidth
  apply Finset.sup_le
  intro X hX
  simp only [mem_filter,mem_powerset] at hX
  obtain ⟨hSub,hOmit,_,hIndep⟩ := hX
  let S (c : Fin k) := univ.filter fun i : Fin (size c) => f ⟨c,i⟩ ∈ X
  have hXMap : (univ.sigma S).map f = X := by
    ext x
    constructor
    · intro hx
      obtain ⟨⟨c,i⟩,hc,rfl⟩ := mem_map.mp hx
      exact (mem_filter.mp (mem_sigma.mp hc).2).2
    · intro hx
      let p' := e.symm ⟨x,hSub hx⟩
      have hp' : f p' = x := by simp [f,p']
      refine mem_map.mpr ⟨p',mem_sigma.mpr ⟨mem_univ _,mem_filter.mpr ⟨mem_univ _,?_⟩⟩,hp'⟩
      exact hp'.symm ▸ hx
  rw [← hXMap,card_map,card_sigma]
  apply sum_le_sum
  intro c _
  have hNoStep (i : Fin (size c)) (hi : i ∈ S c) (j : Fin (size c)) (hj : j ∈ S c) : j.val ≠ i.val + 1 := by
    intro he
    have hlt : i < j := by change i.val < j.val; omega
    exact hIndep _ (mem_filter.mp hi).2 _ (mem_filter.mp hj).2 ((hAdj c i j hlt).mpr (Or.inl he))
  by_cases hCycle : cycle c = true
  · have hSize := hLen c hCycle
    have hNoWrap (i : Fin (size c)) (hi : i ∈ S c) (j : Fin (size c)) (hj : j ∈ S c) :
        ¬ (i.val + 1 = size c ∧ j.val = 0) := by
      intro hh
      have hlt : j < i := by change j.val < i.val; omega
      exact hIndep _ (mem_filter.mp hj).2 _ (mem_filter.mp hi).2 ((hAdj c j i hlt).mpr (Or.inr ⟨hCycle,hh.2,hh.1⟩))
    simpa [componentWidthCap,hCycle] using cycle_width (by omega) (S c) hNoStep hNoWrap
  · by_cases hCenter : c = p.1
    · obtain ⟨d,i⟩ := p
      change c = d at hCenter
      subst d
      have hNot : i ∉ S c := fun h => hOmit (mem_filter.mp h).2
      simpa [componentWidthCap,hCycle] using path_width_omitting (S c) i hNot hNoStep
    · simpa [componentWidthCap,hCycle,hCenter] using path_width (S c) hNoStep

#print axioms eight_ten_component_width_cap
end Erdos151.Order67.RankTwelveCrossing
