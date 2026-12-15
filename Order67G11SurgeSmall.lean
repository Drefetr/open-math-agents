import Order67G11SurgeBonus

/-! At most fifteen units of marked excess allow a single deletion.
When possible, pick a vertex with exactly three high bare contacts.
Otherwise minimise the bare shortfall. -/
namespace Erdos151.Order67.G11Core.Surge
open Finset SimpleGraph G11 G12 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)}

def Hit (G : SimpleGraph (Fin 67)) : Prop :=
  ∃ v ∈ live G univ, G.degree v = 13 ∧ bareDegree G v = 5 ∧ highBareContacts G v = 3

theorem small_excess (ne : (live G univ).Nonempty) :
    8 ≤ poolExcess G ∧ 13 ≤ poolExcess G + (densePool G univ).card := by
  obtain ⟨num,low⟩ := live_minimum_eight ne
  have := live_dense_eight G univ
  have := excess_le_pool G
  have := dense_five ne
  omega

private theorem terminal {x : Fin 67} (h4 : G.CliqueFree 4) (hx : x ∈ live G univ)
    (tiny : poolExcess G ≤ 15) : live G (univ.erase x) = ∅ := by
  by_contra! bad
  have low := (live_minimum_eight bad).2
  have drop := live_drop_eight h4 hx
  have := excess_le_pool G
  dsimp only at drop
  split at drop <;> omega

set_option maxRecDepth 32000 in
private theorem triangle_price {e : Nat} (lo : 312 ≤ e) (hi : e < 314) :
    Pair.limit 66 e .triangle ≤ 44+17*(e-312) := by
  interval_cases e <;> decide +kernel

private theorem remove_one {x : Fin 67} (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (tiny : poolExcess G ≤ 15) (hx : x ∈ live G univ) :
    ∃ e, 312 ≤ e ∧ e ≤ 314 ∧
      3*(36+4*e) ≤ Flow.afterLeaves X + 12*(5-bareDegree G x) ∧
      (e < 314 → Pair.total G .triangle ≤ 44+17*(e-312)+3*highBareContacts G x) := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  let R : Finset (Fin 67) := univ.erase x
  have keep : highSet G ⊆ R := high_kept hd (subset_univ _) hx
  have sub : quiet G ⊆ R := quiet_kept (subset_univ _) hx
  obtain ⟨E,fit,paid⟩ := Pair.leaf_fits G R keep (bare_bound hd) sub cap
    (good_of_live_empty h4 (terminal h4 hx tiny))
  have compl : univ \ R = {x} := by ext; simp [R]
  have count : Rᶜ.card = 1 := by simp [R]
  have low : 312 ≤ E := minimum count (by decide) (by decide) fit
  refine ⟨min E 314,by omega,by omega,?_,?_⟩
  · have step := Tide.price_step hx (subset_univ _)
    have init := leafWidth_univ G X
    have rb : residualBare G univ x = bareDegree G x := rfl
    rw [rb] at step
    unfold Flow.afterLeaves
    unfold R at paid
    omega
  · intro hi
    have line := fit.2 .triangle
    have ord : R.card = 66 := order_eq count
    rw [ord,Pair.Shape.step,Pair.removed,compl,sum_singleton] at line
    have := triangle_price low (by omega)
    omega

theorem small (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (ne : (live G univ).Nonempty) (tiny : poolExcess G ≤ 15) :
    8 ≤ poolExcess G ∧ 13 ≤ poolExcess G + (densePool G univ).card ∧
    ∃ e, 312 ≤ e ∧ e ≤ 314 ∧
      ((Hit G ∧ 3*(36+4*e) ≤ Flow.afterLeaves X ∧
        (e < 314 → Pair.total G .triangle ≤ 53+17*(e-312))) ∨
       (¬Hit G ∧ 3*21*(36+4*e) ≤ 21*Flow.afterLeaves X + 12*poolShortfall G ∧
        (e < 314 → Pair.total G .triangle ≤ 59+17*(e-312)))) := by
  obtain ⟨lo,pop⟩ := small_excess ne
  refine ⟨lo,pop,?_⟩
  by_cases hit : Hit G
  · have yes := hit
    obtain ⟨x,hx,_,b,t⟩ := hit
    obtain ⟨e,a,c,w,h⟩ := remove_one h4 cap X tiny hx
    refine ⟨e,a,c,.inl ⟨yes,by omega,fun l => ?_⟩⟩
    have := h l
    omega
  obtain ⟨x,hx,best⟩ := exists_min_image (live G univ) (fun y => 5-bareDegree G y) ne
  have price : 21*(5-bareDegree G x) ≤ poolShortfall G := by
    have sum := sum_le_sum best
    rw [sum_const,smul_eq_mul] at sum
    exact (Nat.mul_le_mul_right _ (live_minimum_eight ne).1).trans sum
  obtain ⟨e,a,c,w,h⟩ := remove_one h4 cap X tiny hx
  refine ⟨e,a,c,.inr ⟨hit,by omega,fun l => ?_⟩⟩
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  have t := (highBareContacts_le G x).trans (live_low hd hx)
  have := h l
  omega

#print axioms small
end Erdos151.Order67.G11Core.Surge
