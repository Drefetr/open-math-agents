import Order67ThirteenHighTwelveDegreeTwoCycleEncoding
import Order67ThirteenHighTwelveEightTenSupportBudget
import Order67ThirteenHighTwelveNoEightNoTenOneLowerComponents

/-! The bare high graph of the eight-spoke tens is a disjoint union of labelled paths and cycles. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open TwelveHighUpper (eightTenHighs)

abbrev EightTenComponents (G : SimpleGraph (Fin 67)) (H : Finset (Fin 67)) :=
  ((bareGraphOn G H).induce ({x | x.val ∈ eightTenHighs G H} : Set H)).ConnectedComponent

open Classical in
theorem rank_twelve_eight_ten_component_coordinates
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} :
    let P := eightTenHighs G H
    let κ := EightTenComponents G H
    ∃ size : κ → ℕ, ∃ cycle : κ → Bool, ∃ e : (Σ c : κ, Fin (size c)) ≃ P,
      (∀ c, 0 < size c) ∧ (∀ c, cycle c = true → 4 ≤ size c) ∧
      (∀ c (i j : Fin (size c)), i < j →
        (Bare G (e ⟨c,i⟩).val (e ⟨c,j⟩).val ↔
          j.val = i.val + 1 ∨ (cycle c = true ∧ i.val = 0 ∧ j.val + 1 = size c))) ∧
      (∀ c d (i : Fin (size c)) (j : Fin (size d)), c ≠ d → ¬ Bare G (e ⟨c,i⟩).val (e ⟨d,j⟩).val) := by
  intro P κ
  let B := bareGraphOn G H
  let A : Set H := {x | x.val ∈ P}
  let f : H ↪ Fin 67 := Function.Embedding.subtype _
  have hPH : P ⊆ H := filter_subset _ _
  have hMap : univ.map f = H := by
    ext x
    simp only [mem_map,mem_univ,true_and]
    exact ⟨fun ⟨y,hy⟩ => hy ▸ y.property, fun hx => ⟨⟨x,hx⟩,rfl⟩⟩
  have hDeg (x : H) (hx : x ∈ A) : (univ.filter (B.Adj x)).card = 2 := by
    have he : (univ.filter (B.Adj x)).map f = H.filter (Bare G x.val) := by
      calc
        _ = (univ.map f).filter (Bare G x.val) := by
          rw [filter_map]
          congr 1
        _ = _ := congrArg (Finset.filter (Bare G x.val)) hMap
    have hh : bareContacts G H x.val = 2 := by
      obtain ⟨_,hx8,hx10⟩ := mem_filter.mp (show x.val ∈ P from hx)
      obtain ⟨h1,h2⟩ := bare_row_cut (G := G) (H := H) x.val
      omega
    rw [← card_map f,he]
    exact hh
  have hTri (x y z : H) (hxy : B.Adj x y) (hxz : B.Adj x z) (hyz : B.Adj y z) : False :=
    hxy.2 ⟨z.val,hxz.1.symm,hyz.1.symm⟩
  obtain ⟨size,cycle,e,hPos,hLen,hAdj,hDisj⟩ := degree_two_component_cycle_encoding (G := B) (A := A) hDeg hTri
  let eA : A ≃ P :=
    { toFun := fun x => ⟨x.val.val,x.property⟩
      invFun := fun x => ⟨⟨x.val,hPH x.property⟩,x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact ⟨size,cycle,e.trans eA,hPos,hLen,hAdj,hDisj⟩

#print axioms rank_twelve_eight_ten_component_coordinates
end Erdos151.Order67.RankTwelveCrossing
