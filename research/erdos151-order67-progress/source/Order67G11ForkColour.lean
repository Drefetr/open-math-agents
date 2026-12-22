import Order67G11StarWidthBase
import Order67G11ThirdColour

namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12 G11Core Pair
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

set_option maxRecDepth 32000 in
theorem colour_split (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (hc : Erdos151.Order67.highCount G = 26)
    (x12 : (Band.heavySet G).card ≤ 12)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    3*(7666 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 6*Flow.afterLeaves X ∨
    3*(12903 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 10*Flow.afterLeaves X := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  have hu : ∃ c, GoodEdgeColoring
      ((markedGraph (labelOriginal G)).induce (↑(univ : Finset (Fin 67)) : Set (Fin 67))) c := by
    obtain ⟨c,hc⟩ := good
    exact ⟨(fun u v => c u.val v.val),fun u v => hc.1 u.val v.val,
      fun a b d => hc.2 a.val b.val d.val⟩
  obtain ⟨E,δ,⟨feas,_⟩,weight,pay⟩ := Third.comparison G univ (subset_univ _)
    (Surge.bare_bound hd) cap (subset_univ _) hu (fun _ => 0)
    (fun P => Third.price_full (Third.included X (fun v => stars_of_three (X v))) rfl P)
  rw [card_univ,Fintype.card_fin] at feas
  obtain ⟨t,ht,he⟩ := TriangleTwelve.twelve_covered (by decide : 13 ≤ 13) feas
  change some 326 = some t at ht
  have lo := (Option.some.inj ht).trans_le he
  rw [card_univ,Fintype.card_fin,sum_const_zero] at weight
  have width : 12*E + δ ≤ Flow.afterLeaves X := by
    have sub := leafWidth_univ G X
    unfold Flow.afterLeaves
    omega
  have := psi_upper hc
  by_cases low : E ≤ 327
  · left
    have bound : squareLimit 67 E ≤ 78 + 37 * (E-326) := by
      interval_cases E <;> decide +kernel
    omega
  right
  by_cases medium : E ≤ 329
  · have bound : squareLimit 67 E ≤ 150 + 40 * (E-328) := by
      interval_cases E <;> decide +kernel
    omega
  omega

#print axioms colour_split
end Erdos151.Order67.G11.Frontier.Transfer
