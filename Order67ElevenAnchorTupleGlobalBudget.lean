import Order67ElevenAnchorTupleBudget

/-! The sum of certified local minima fits the physical degree budget. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
theorem eleven_anchor_local_minima_global_budget
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67)))
    (e : ∀ k : Fin 11, Fin ((privateGroup (G := G) I (g k).1).card) ≃
      (privateGroup (G := G) I (g k).1 : Set (Fin 67))) :
    let R := residue (G := G) I
    let j := f.toEmbedding.trans (Function.Embedding.subtype _)
    let B := G.comap j
    let anchor := fun k => elevenAnchorLinkMask f (g k).1
    2 * (G.induce (R : Set (Fin 67))).edgeFinset.card +
      (∑ x ∈ R, (ordinaryNeighbors (G := G) I x).card) +
      (∑ k : Fin 11, elevenLocalPrivateMinimum
        (n := (privateGroup (G := G) I (g k).1).card) (elevenResidualRow B) anchor k) ≤
      13 * R.card := by
  let R := residue (G := G) I
  let j : Fin z ↪ Fin 67 := f.toEmbedding.trans (Function.Embedding.subtype _)
  let B := G.comap j
  let anchor := fun k => elevenAnchorLinkMask f (g k).1
  let cross := fun a => crossContacts (G := G) I R a
  have hMins := sum_le_sum (s := (univ : Finset (Fin 11))) (fun k _ =>
    eleven_anchor_local_minimum_le_cross hG hNo14 hI hSize f g k (e k))
  change (∑ k : Fin 11, elevenLocalPrivateMinimum
      (n := (privateGroup (G := G) I (g k).1).card) (elevenResidualRow B) anchor k) ≤
    ∑ k : Fin 11, cross (g k).1 at hMins
  have hReindex : (∑ k : Fin 11, cross (g k).1) = ∑ a ∈ I, cross a := by
    calc
      (∑ k : Fin 11, cross (g k).1) = ∑ a : (I : Set (Fin 67)), cross a.1 :=
        Equiv.sum_comp g (fun a => cross a.1)
      _ = ∑ a ∈ I, cross a := by simpa using (Finset.sum_attach I cross)
  rw [hReindex] at hMins
  have hPhys := eleven_anchor_physical_degree_and_ordinary_budget hG hNo14 hLocal
  dsimp only at hPhys ⊢
  exact Nat.le_trans (Nat.add_le_add_left hMins _) hPhys.2.2

end Erdos151.Order67
