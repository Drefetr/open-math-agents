import Order67G11ThirdCompare
import Order67G11FrontierWeights
import Order67G11Flow

namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph RootedColoring Residual Generalisation12.Luna G11 G12 G11Core Pair
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem psi_upper (hc : Erdos151.Order67.highCount G = 26) :
    (∑ v, psi (G.degree v) (bareDegree G v)) ≤ 171 + 10*(Band.heavySet G).card := by
  have upper (v : Fin 67) (_ : v ∈ univ) :
      psi (G.degree v) (bareDegree G v) ≤ 1 + (if v ∈ highSet G then 4 else 0) +
      (if v ∈ Band.heavySet G then 10 else 0) := by
    simp only [psi,highSet,Band.heavySet,mem_filter,mem_univ,true_and]
    have top : Shape.square.weight (bareDegree G v) ≤ 14 := Nat.min_le_right _ _
    by_cases small : bareDegree G v ≤ 9
    · rw [show Shape.square.weight (bareDegree G v) = 0 by
            simp [Shape.weight,show bareDegree G v - 9 = 0 by omega]]
      split_ifs <;> omega
    by_cases eq : bareDegree G v = 10
    · rw [eq,show Shape.square.weight 10 = 1 by decide]
      split_ifs <;> omega
    split_ifs <;> omega
  have total := sum_le_sum upper
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,sum_const,
    smul_eq_mul,smul_eq_mul,smul_eq_mul,card_univ,Fintype.card_fin,
    show univ.filter (· ∈ highSet G) = highSet G by ext; simp,
    show univ.filter (· ∈ Band.heavySet G) = Band.heavySet G by ext; simp] at total
  change (highSet G).card = 26 at hc
  omega

set_option maxRecDepth 32000 in
theorem colour_book (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (hc : Erdos151.Order67.highCount G = 26)
    (x13 : (Band.heavySet G).card ≤ 13)
    (good : ∃ c, GoodEdgeColoring (markedGraph (labelOriginal G)) c) :
    3*(12895 + ∑ v, psi (G.degree v) (bareDegree G v)) ≤ 10*Flow.afterLeaves X := by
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
  by_cases low : E ≤ 329
  · have bound : squareLimit 67 E ≤ 78+40*(E-326) := by
      interval_cases E <;> decide +kernel
    omega
  omega

#print axioms colour_book
end Erdos151.Order67.G11.Frontier.Transfer
