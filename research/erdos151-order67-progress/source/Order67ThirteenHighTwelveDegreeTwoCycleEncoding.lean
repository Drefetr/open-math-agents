import Order67ThirteenHighTwelveDegreeTwoLabels

/-! Triangle-free degree-two components have path and cycle descriptions with cycles of length at least four. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem degree_two_component_cycle_encoding
    {V : Type*} [Fintype V] {G : SimpleGraph V} {A : Set V}
    (hDeg : ∀ x ∈ A, (univ.filter (G.Adj x)).card = 2)
    (hTri : ∀ x y z, G.Adj x y → G.Adj x z → G.Adj y z → False) :
    let κ := (G.induce A).ConnectedComponent
    ∃ size : κ → ℕ, ∃ cycle : κ → Bool, ∃ e : (Σ c : κ, Fin (size c)) ≃ A,
      (∀ c, 0 < size c) ∧ (∀ c, cycle c = true → 4 ≤ size c) ∧
      (∀ c (i j : Fin (size c)), i < j →
        (G.Adj (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c))) ∧
      (∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ G.Adj (e ⟨c,i⟩).val (e ⟨d,j⟩).val) := by
  intro κ
  obtain ⟨len,e,close,hComp,hAdj,_,_,_,_⟩ := degree_two_component_labels hDeg
  let size (c : κ) := len c + 1
  let cycle (c : κ) := decide (1 < len c ∧ close c)
  have hSize (c : κ) : 0 < size c := Nat.succ_pos _
  refine ⟨size,cycle,e,hSize,?_,?_,?_⟩
  · intro c hc
    have hcl : 1 < len c ∧ close c := of_decide_eq_true hc
    change 4 ≤ len c + 1
    by_contra! hn
    have h2 : len c = 2 := by omega
    let x : Fin (len c + 1) := 0
    let y : Fin (len c + 1) := ⟨1, by omega⟩
    let z : Fin (len c + 1) := ⟨2, by omega⟩
    have hxy : x < y := by change 0 < 1; decide
    have hxz : x < z := by change 0 < 2; decide
    have hyz : y < z := by change 1 < 2; decide
    exact hTri _ _ _
      ((hAdj c x y hxy).mpr (Or.inl rfl))
      ((hAdj c x z hxz).mpr (Or.inr ⟨rfl,h2.symm,hcl.2⟩))
      ((hAdj c y z hyz).mpr (Or.inl rfl))
  · intro c i j hij
    rw [hAdj c i j hij]
    constructor
    · intro h
      rcases h with h | ⟨hi,hj,hc⟩
      · exact Or.inl h
      · by_cases hLen : 1 < len c
        · exact Or.inr ⟨decide_eq_true ⟨hLen,hc⟩,hi,by simp [size,hj]⟩
        · have hlt : i.val < j.val := hij
          exact Or.inl (by omega)
    · intro h
      rcases h with h | ⟨hc,hi,hj⟩
      · exact Or.inl h
      · have hClose : 1 < len c ∧ close c := of_decide_eq_true hc
        exact Or.inr ⟨hi,by change j.val + 1 = len c + 1 at hj; omega,hClose.2⟩
  · intro c d i j hne hAdj
    have h' : (G.induce A).Adj (e ⟨c,i⟩) (e ⟨d,j⟩) := hAdj
    have he := ConnectedComponent.sound h'.toWalk.reachable
    rw [hComp c i,hComp d j] at he
    exact hne he

#print axioms degree_two_component_cycle_encoding
end Erdos151.Order67.RankTwelveCrossing
