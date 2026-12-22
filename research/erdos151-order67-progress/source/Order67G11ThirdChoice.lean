import Order67G11ThirdDebit
import Order67G11SquareAverage
import Order67G11SquareDelete

namespace Erdos151.Order67.G11.Frontier.Transfer.Third
open Finset SimpleGraph Generalisation12.Luna G11 G12 G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

theorem cost_bound (hd : ∀ y, G.degree y ≤ 13) {x} (hx : x ∈ live G univ) :
    (∑ y, cost G x y) ≤ 15 + 2*(univ.filter (rich G x)).card ∧
      (univ.filter (rich G x)).card ≤ 5 := by
  let F := univ.filter (rich G x)
  constructor
  · let U := univ.filter (fun y => G.Adj x y ∧ y ∉ live G univ)
    let V := (live G univ).filter ((markedGraph (labelOriginal G)).Adj x)
    have sub : U ∪ V ⊆ G.neighborFinset x := by
      intro y hy
      rw [mem_neighborFinset]
      rcases mem_union.mp hy with a|a
      · exact (mem_filter.mp a).2.1
      exact (mem_filter.mp a).2.1
    have sep : Disjoint U V := disjoint_left.mpr fun _ a b =>
      (mem_filter.mp a).2.2 (mem_filter.mp b).1
    have top := (card_le_card sub).trans ((G.card_neighborFinset_eq_degree x).trans_le (hd x))
    rw [card_union_of_disjoint sep] at top
    have lo : 8 ≤ V.card := live_degree hx
    unfold cost
    rw [sum_add_distrib,← sum_filter,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
    change U.card * 3 + F.card * 2 ≤ 15 + 2*F.card
    omega
  · exact (card_le_card (show F ⊆ univ.filter (Bare G x) from fun y hy =>
      mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hy).2.1⟩)).trans (live_low hd hx)

private theorem small_fee (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (x7 : (Band.heavySet G).card ≤ 7)
    (ne : (live G univ).Nonempty) (d : poolShortfall G ≤ 10) :
    ∃ x ∈ live G univ, bareDegree G x = 5 ∧
      (21-poolShortfall G)*(univ.filter (rich G x)).card ≤ 35 := by
  let F := (live G univ).filter (fun x => bareDegree G x = 5)
  have many : 21-poolShortfall G ≤ F.card := by
    have point := sum_le_sum (s:=live G univ) (fun x hx => show
      1 ≤ (5-bareDegree G x) + (if bareDegree G x = 5 then 1 else 0) by
        have hd : G.degree x ≤ 13 := by
          simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 x)
        have b := (live_degree hx).trans (insideMarked_mono G (subset_univ _) x)
        rw [insideMarked_univ] at b
        split <;> omega)
    rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_one] at point
    have := (live_minimum_eight ne).1
    unfold poolShortfall F
    omega
  let f := fun x => (univ.filter (rich G x)).card
  obtain ⟨x,hx,best⟩ := exists_min_image F f (card_pos.mp (by omega))
  have lo := sum_le_sum best
  rw [sum_const,smul_eq_mul] at lo
  have hi : (∑ x ∈ F, f x) ≤ 35 := by
    simp only [f,card_filter]
    rw [sum_comm]
    have upper (y : Fin 67) (_ : y ∈ univ) :
        (∑ x ∈ F, if rich G x y then 1 else 0) ≤ if y ∈ Band.heavySet G then 5 else 0 := by
      rw [← card_filter]
      by_cases b12 : 12 ≤ bareDegree G y
      · rw [if_pos (show y ∈ Band.heavySet G from mem_filter.mpr ⟨mem_univ _,by omega⟩)]
        refine le_trans ?_ (show bareDegree G y - highBareContacts G y ≤ 5 by
          have := anchor_twelve_limit h4 cap (X y)
          omega)
        rw [show bareDegree G y - highBareContacts G y =
          ((univ.filter (Bare G y)) \ ((highSet G).filter (Bare G y))).card from
            (card_sdiff_of_subset (filter_subset_filter _ (subset_univ _))).symm]
        apply card_le_card
        intro v hv
        obtain ⟨vf,b,_⟩ := mem_filter.mp hv
        refine mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem_univ _,low_bare_flip G b⟩,fun h => ?_⟩
        have := (mem_filter.mp (mem_filter.mp h).1).2
        have := (mem_filter.mp vf).2
        omega
      simp [rich,b12]
    have t := sum_le_sum upper
    rw [← sum_filter,sum_const,smul_eq_mul,show univ.filter (· ∈ Band.heavySet G) =
      Band.heavySet G by ext; simp] at t
    exact t.trans (by omega)
  exact ⟨x,(mem_filter.mp hx).1,(mem_filter.mp hx).2,
    (Nat.mul_le_mul_right _ many).trans (lo.trans hi)⟩

theorem choose (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13) (x7 : (Band.heavySet G).card ≤ 7)
    (ne : (live G univ).Nonempty) :
    ∃ x ∈ live G univ, 13*(5-bareDegree G x) + 8 ≤ poolShortfall G ∧
      (∑ y, cost G x y) + 16 ≤ 19 + 2*poolShortfall G := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  have debt := (pool_caps G hd ne).2.2.1
  have lo := (Surge.small_excess ne).1
  by_cases d10 : poolShortfall G ≤ 10
  · obtain ⟨x,hx,b,cheap⟩ := small_fee h4 cap X x7 ne d10
    have pay := (cost_bound hd hx).1
    refine ⟨x,hx,by omega,?_⟩
    have cases : poolShortfall G = 8 ∨ poolShortfall G = 9 ∨ poolShortfall G = 10 := by omega
    rcases cases with eq | eq | eq <;> rw [eq] at cheap <;> omega
  obtain ⟨x,hx,best⟩ := exists_min_image (live G univ) (fun y => 5-bareDegree G y) ne
  have price : 21*(5-bareDegree G x) ≤ poolShortfall G := by
    have sum := sum_le_sum best
    rw [sum_const,smul_eq_mul] at sum
    exact (Nat.mul_le_mul_right _ (live_minimum_eight ne).1).trans sum
  obtain ⟨le,rr⟩ := cost_bound hd hx
  exact ⟨x,hx,by omega,by omega⟩

#print axioms choose
end Erdos151.Order67.G11.Frontier.Transfer.Third
