import Order67ElevenAnchorTuplePhysical
import Order67ElevenAnchorTupleMinimum
import Order67ElevenAnchorPrivateCost

/-! The finite local minimum is a lower bound on physical cross contacts. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_local_minimum_le_cross
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z n : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (k : Fin 11)
    (e : Fin n ≃ (privateGroup (G := G) I (g k).1 : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    let B := G.comap j
    elevenLocalPrivateMinimum (n := n) (elevenResidualRow B)
      (fun b => elevenAnchorLinkMask f (g b).1) k ≤
      crossContacts (G := G) I (residue (G := G) I) (g k).1 := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let anchor := fun b => elevenAnchorLinkMask f (g b).1
  let masks := fun t : Fin n => elevenPrivateMask f (e t).1
  let weight := fun t : Fin 67 => (maskFinset (n := z) (elevenPrivateMask f t)).card
  have hChoice := eleven_anchor_actual_private_tuple_mem hG hNo14 hI hSize f g k e
  have hMin := eleven_local_private_minimum_le_choice (n := n) (elevenResidualRow B)
    anchor k (List.ofFn masks) hChoice
  have hList : elevenTupleCost (z := z) (List.ofFn masks) = ∑ t : Fin n, weight (e t).1 := by
    simp [elevenTupleCost, masks, weight, List.sum_ofFn]
  have hSum : (∑ t : Fin n, weight (e t).1) =
      ∑ t ∈ privateGroup (G := G) I (g k).1, weight t := by
    calc
      (∑ t : Fin n, weight (e t).1) = ∑ t : (privateGroup (G := G) I (g k).1 : Set (Fin 67)), weight t.1 :=
        Equiv.sum_comp e (fun t => weight t.1)
      _ = ∑ t ∈ privateGroup (G := G) I (g k).1, weight t := by
        simpa using (Finset.sum_attach (privateGroup (G := G) I (g k).1) weight)
  have hCross := eleven_anchor_private_mask_cross_cost f (g k).1
  dsimp only at hMin ⊢
  rw [hList, hSum] at hMin
  simpa [weight] using hMin.trans_eq hCross.symm

end Erdos151.Order67
