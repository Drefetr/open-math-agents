import Order67G11FlowPath

/-! Translate an initial certificate to a bound on the sum of original
degree prices, keeping a single family of chosen retained sets. -/
namespace Erdos151.Order67.G11Core.Flow
open Finset SimpleGraph G11 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} {u : Nat}
variable {B : Goal} {v : Nat}

noncomputable def afterLeaves (X : ∀ x, SharedRoot G x 13) : Nat :=
  3*residualW G univ - ∑ x, leafBonus (G.degree x) (bareDegree G x) (X x).I.card

theorem afterLeaves_sum (X : ∀ x, SharedRoot G x 13) :
    afterLeaves X = ∑ x, (3*(G.degree x + bareDegree G x) -
        leafBonus (G.degree x) (bareDegree G x) (X x).I.card) := by
  have split := sum_congr (s₁ := (univ : Finset (Fin 67))) rfl
    (fun x _ => Nat.sub_add_cancel (show leafBonus (G.degree x) (bareDegree G x) (X x).I.card ≤
      3*(G.degree x + bareDegree G x) by
        unfold leafBonus starBonus
        split <;> split <;> omega))
  rw [sum_add_distrib,← mul_sum] at split
  unfold afterLeaves
  rw [residualW_univ]
  omega

theorem solve (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ x, SharedRoot G x 13)
    (hu : (densePool G univ).card ≤ u) (closed : Closed u B)
    (cur : Legal u 0 (live G univ).card (liveExcess G univ) (poolShortfall G))
    (claim : B 0 (live G univ).card (liveExcess G univ) (poolShortfall G) v) :
    3*v + (∑ x, leafBonus (G.degree x) (bareDegree G x) (X x).I.card) ≤
      3*residualW G univ := by
  have paid := follow h4 cap hu closed (subset_univ _) (v:=v)
    (by simpa only [compl_univ,card_empty,liveDebt_univ] using cur)
    (by simpa only [compl_univ,card_empty,liveDebt_univ] using claim)
  have := leafWidth_univ G X
  omega

theorem solve_le (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (hc : Erdos151.Order67.highCount G = 23)
    (X : ∀ x, SharedRoot G x 13) (ne : (live G univ).Nonempty)
    (hu : (densePool G univ).card ≤ u) (he : poolEnergy G ≤ 91) (closed : Closed u B)
    (claim : ∀ e, e ≤ poolExcess G → Legal u 0 (live G univ).card e (poolShortfall G) →
      B 0 (live G univ).card e (poolShortfall G) v) :
    3*v ≤ afterLeaves X := by
  have hd (x : Fin 67) : G.degree x ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 x)
  have ok := initial hd hu ne (population hd hc) he
  exact Nat.le_sub_of_add_le (solve h4 cap X hu closed ok (claim _ (excess_le_pool G) ok))

#print axioms afterLeaves_sum
#print axioms solve
#print axioms solve_le
end Erdos151.Order67.G11Core.Flow