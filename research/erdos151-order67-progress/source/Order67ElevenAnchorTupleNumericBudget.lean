import Order67ElevenAnchorTupleGlobalBudget
import Order67ElevenAnchorReplayCounts

/-! Express the local-minima budget entirely in labeled mask coordinates. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_numeric_local_minima_budget
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67)))
    (e : ∀ k : Fin 11, Fin ((privateGroup (G := G) I (g k).1).card) ≃
      (privateGroup (G := G) I (g k).1 : Set (Fin 67))) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    let B := G.comap j
    let anchor := fun k => elevenAnchorLinkMask f (g k).1
    2 * B.edgeFinset.card +
      (∑ i : Fin z, ((univ : Finset (Fin 11)).filter fun k =>
        (anchor k).testBit i.val = true).card) +
      (∑ k : Fin 11, elevenLocalPrivateMinimum
        (n := (privateGroup (G := G) I (g k).1).card) (elevenResidualRow B) anchor k) ≤ 13 * z := by
  let R := residue (G := G) I
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let anchor := fun k => elevenAnchorLinkMask f (g k).1
  have hOrd (i : Fin z) : ((univ : Finset (Fin 11)).filter fun k =>
      (anchor k).testBit i.val = true).card = (ordinaryNeighbors (G := G) I (f i).1).card := by
    have h := eleven_anchor_anchor_filter_card g (fun a => G.Adj a (f i).1)
    have hEq : I.filter (fun a => G.Adj a (f i).1) = ordinaryNeighbors (G := G) I (f i).1 := by
      ext a
      simp [ordinaryNeighbors, G.adj_comm]
    rw [← hEq]
    simpa only [anchor, eleven_anchor_link_mask_bit] using h
  have hOrdSum : (∑ i : Fin z, ((univ : Finset (Fin 11)).filter fun k =>
      (anchor k).testBit i.val = true).card) =
      ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card := by
    calc
      (∑ i : Fin z, ((univ : Finset (Fin 11)).filter fun k =>
          (anchor k).testBit i.val = true).card) =
          ∑ i : Fin z, (ordinaryNeighbors (G := G) I (f i).1).card :=
        sum_congr rfl (fun i _ => hOrd i)
      _ = ∑ x : (R : Set (Fin 67)), (ordinaryNeighbors (G := G) I x.1).card :=
        Equiv.sum_comp f (fun x => (ordinaryNeighbors (G := G) I x.1).card)
      _ = ∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card := by
        simpa using (Finset.sum_attach R (fun x => (ordinaryNeighbors (G := G) I x).card))
  have hCard : R.card = z := by
    have h := Fintype.card_congr f
    simpa [R] using h.symm
  have hEdge := eleven_anchor_labeled_residue_edges f
  have hBudget := eleven_anchor_local_minima_global_budget hG hNo14 hI hLocal hSize f g e
  dsimp only at hBudget ⊢
  rw [hEdge, hOrdSum]
  exact hBudget.trans_eq (congrArg (fun x : Nat => 13 * x) hCard)

end Erdos151.Order67
