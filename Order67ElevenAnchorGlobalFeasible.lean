import Order67ElevenAnchorTuplePhysical
import Order67ElevenAnchorGlobalCheck

/-! Every anchor has a realizable labeled private-mask tuple. -/

namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

def elevenGlobalLocalFeasibleCheck {z : Nat} (rows : Fin z → Nat)
    (p anchor : Fin 11 → Nat) : Bool :=
  elevenAllFin 11 fun k => !(elevenLocalPrivateChoices (n := p k) rows anchor k).isEmpty

open Classical in
theorem eleven_anchor_actual_local_feasible_check
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {z : Nat}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 11)
    (f : Fin z ≃ (residue (G := G) I : Set (Fin 67)))
    (g : Fin 11 ≃ (I : Set (Fin 67)))
    (e : ∀ k : Fin 11, Fin ((privateGroup (G := G) I (g k).1).card) ≃
      (privateGroup (G := G) I (g k).1 : Set (Fin 67))) :
    let B := G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))
    elevenGlobalLocalFeasibleCheck (elevenResidualRow B)
      (fun k => (privateGroup (G := G) I (g k).1).card)
      (fun k => elevenAnchorLinkMask f (g k).1) = true := by
  unfold elevenGlobalLocalFeasibleCheck
  apply (eleven_all_fin_iff _ _).mpr
  intro k
  have hm := eleven_anchor_actual_private_tuple_mem hG hNo14 hI hSize f g k (e k)
  dsimp only at hm
  cases heq : elevenLocalPrivateChoices
      (n := (privateGroup (G := G) I (g k).1).card)
      (elevenResidualRow (G.comap (f.toEmbedding.trans (Function.Embedding.subtype _))))
      (fun b => elevenAnchorLinkMask f (g b).1) k with
  | nil => simp [heq] at hm
  | cons a as => simp [heq]

end Erdos151.Order67
