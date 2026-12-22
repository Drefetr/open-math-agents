import Order67ElevenAnchorReplayCounts
import Order67ElevenAnchorCrossCosts

/-! Per-residual-vertex degree capacity in finite replay coordinates. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_saturated_private_degree
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    {x : Fin 67} (hx : x ∈ residue (G := G) I) :
    (I.filter fun a => (privateGroup (G := G) I a).card = 3).card ≤
      ∑ a ∈ I, ((privateGroup (G := G) I a).filter (G.Adj x)).card := by
  let Sat := I.filter fun a => (privateGroup (G := G) I a).card = 3
  have hOne : ∀ a ∈ Sat, 1 ≤ ((privateGroup (G := G) I a).filter (G.Adj x)).card := by
    intro a ha
    obtain ⟨haI, hp⟩ := mem_filter.mp ha
    exact eleven_anchor_saturated_meets_residue hNo14 hI hSize haI hp hx
  have hSum : Sat.card ≤ ∑ a ∈ Sat, ((privateGroup (G := G) I a).filter (G.Adj x)).card := by
    simpa using sum_le_sum (s := Sat) hOne
  have hSatSub : Sat ⊆ I := filter_subset _ _
  have hSub := sum_le_sum_of_subset_of_nonneg (f := fun a =>
    ((privateGroup (G := G) I a).filter (G.Adj x)).card)
    hSatSub (fun _ _ _ => Nat.zero_le _)
  exact hSum.trans hSub

open Classical in
/-- Every residual mask row has room for its ordinary anchor contacts and one
private contact from each saturated group. -/
theorem eleven_anchor_replay_degree_capacity
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67))) (i : Fin z) :
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    let B := G.comap j
    let masks := fun k => elevenAnchorLinkMask f (g k).1
    (maskFinset (n := z) (elevenResidualRow B i)).card +
      ((univ : Finset (Fin 11)).filter fun k => (masks k).testBit i.val = true).card +
      ((univ : Finset (Fin 11)).filter fun k => (privateGroup (G := G) I (g k).1).card = 3).card ≤ 13 := by
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let x : Fin 67 := (f i).1
  have hRow : (maskFinset (n := z) (elevenResidualRow B i)).card =
      ((residue (G := G) I).filter (G.Adj x)).card := by
    have h := eleven_anchor_residue_filter_card f (G.Adj x)
    simpa [elevenResidualRow, B, j, x] using h
  have hOrd : ((univ : Finset (Fin 11)).filter fun k =>
      (elevenAnchorLinkMask f (g k).1).testBit i.val = true).card =
      (ordinaryNeighbors (G := G) I x).card := by
    have h := eleven_anchor_anchor_filter_card g (fun a => G.Adj a x)
    have hEq : I.filter (fun a => G.Adj a x) = ordinaryNeighbors (G := G) I x := by
      ext a
      simp [ordinaryNeighbors, G.adj_comm]
    rw [← hEq]
    simpa only [eleven_anchor_link_mask_bit, x] using h
  have hSat : ((univ : Finset (Fin 11)).filter fun k =>
      (privateGroup (G := G) I (g k).1).card = 3).card =
      (I.filter fun a => (privateGroup (G := G) I a).card = 3).card :=
    by
      convert eleven_anchor_anchor_filter_card g
        (fun a : Fin 67 => (privateGroup (G := G) I a).card = 3) using 1 <;>
        congr 1 <;> ext t <;> simp
  have hPrivate := eleven_anchor_saturated_private_degree hNo14 hI hSize (f i).property
  have hDegree := eleven_anchor_residue_pointwise_cap (I := I) hG hNo14 x
  dsimp only at hDegree ⊢
  rw [hRow, hOrd, hSat]
  dsimp only [x] at *
  omega

end Erdos151.Order67
