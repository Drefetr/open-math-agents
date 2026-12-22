import Order67G11SquareResidual
import Order67G11TransferCheap
import Order67G11SurgeSmall

/-! Count the actual lost square weight at each high neighbour,
rather than paying the maximum increment five on every edge. -/
namespace Erdos151.Order67.G11.Frontier.Transfer
open Finset SimpleGraph G12 Generalisation12.Luna G11Core
open scoped Classical
variable {G : SimpleGraph (Fin 67)}

private theorem square_loss (x : Fin 67) (hb : ∀ v, bareDegree G v ≤ 13)
    (keep : highSet G ⊆ univ.erase x)
    {c : Nat} (small : (∑ y ∈ (highSet G).filter (Bare G x), debit (bareDegree G y)) ≤ c) :
    Pair.total G .square ≤
      (∑ v ∈ univ.erase x, Pair.Shape.square.weight (bareContacts G (univ.erase x) v)) + c := by
  let R := univ.erase x
  have sub (v : Fin 67) :
      bareContacts G R v + (if Bare G x v then 1 else 0) = bareDegree G v := by
    have eq := bareContacts_partition (G := G) (I := univ) (H := R) v
    have flip : Bare G v x ↔ Bare G x v :=
      ⟨fun e => ⟨e.1.symm,fun ⟨y,a,b⟩ => e.2 ⟨y,b,a⟩⟩,
       fun e => ⟨e.1.symm,fun ⟨y,a,b⟩ => e.2 ⟨y,b,a⟩⟩⟩
    rw [univ_inter,show univ \ R = {x} by ext; simp [R],add_comm] at eq
    rw [show bareContacts G {x} v = if Bare G x v then 1 else 0 by
          simp only [bareContacts,card_filter,sum_singleton,flip]] at eq
    exact eq
  have inc : ∀ i : Fin 14, Pair.Shape.square.weight i.val ≤
      Pair.Shape.square.weight (i.val-1) + debit i.val := by decide +kernel
  have point (v : Fin 67) (_ : v ∈ highSet G) :
      Pair.Shape.square.weight (bareDegree G v) ≤
      Pair.Shape.square.weight (bareContacts G R v) +
        (if Bare G x v then debit (bareDegree G v) else 0) := by
    have eq := sub v
    by_cases a : Bare G x v
    · rw [if_pos a] at eq ⊢
      rw [show bareContacts G R v = bareDegree G v - 1 by omega]
      exact inc ⟨_,Nat.lt_succ_of_le (hb v)⟩
    rw [if_neg a,add_zero] at eq ⊢
    exact le_of_eq (congrArg _ eq.symm)
  have bound := sum_le_sum point
  rw [sum_add_distrib,← sum_filter] at bound
  exact bound.trans (Nat.add_le_add (sum_le_sum_of_subset keep) small)

private theorem terminal {x : Fin 67} (h4 : G.CliqueFree 4) (hx : x ∈ live G univ)
    (tiny : poolExcess G ≤ 15) : live G (univ.erase x) = ∅ := by
  by_contra! bad
  have low := (live_minimum_eight bad).2
  have drop := live_drop_eight h4 hx
  have := excess_le_pool G
  dsimp only at drop
  split at drop <;> omega

set_option maxRecDepth 32000 in
theorem debit_book (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (tiny : poolExcess G ≤ 15) {x} (hx : x ∈ live G univ)
    {c : Nat} (small : (∑ y ∈ (highSet G).filter (Bare G x), debit (bareDegree G y)) ≤ c) :
    ∃ E, 312 ≤ E ∧
      3*(36+4*E) ≤ Flow.afterLeaves X + 12*(5-bareDegree G x) ∧
      (E = 312 → Pair.total G .square ≤ 57+c) ∧
      (E = 313 → Pair.total G .square ≤ 89+c) ∧
      (E = 314 → Pair.total G .square ≤ 115+c) ∧
      (E = 315 → Pair.total G .square ≤ 140+c) ∧
      (E = 316 → Pair.total G .square ≤ 211+c) := by
  have hd (z : Fin 67) : G.degree z ≤ 13 := by
    simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)
  let R : Finset (Fin 67) := univ.erase x
  have keep : highSet G ⊆ R := Surge.high_kept hd (subset_univ _) hx
  have sub : quiet G ⊆ R := Surge.quiet_kept (subset_univ _) hx
  obtain ⟨E,fit,cut,paid⟩ := leaf_square G R keep (Surge.bare_bound hd) sub cap
    (good_of_live_empty h4 (terminal h4 hx tiny))
  have count : Rᶜ.card = 1 := by simp [R]
  have low : 312 ≤ E := Surge.minimum count (by decide) (by decide) fit
  have width : 3*(36+4*E) ≤ Flow.afterLeaves X + 12*(5-bareDegree G x) := by
    have step := Tide.price_step hx (subset_univ _)
    have init := leafWidth_univ G X
    have rb : residualBare G univ x = bareDegree G x := rfl
    rw [rb] at step
    unfold Flow.afterLeaves
    unfold R at paid
    omega
  have ord : R.card = 66 := Surge.order_eq count
  rw [ord] at cut
  have bound : Pair.total G .square ≤ squareLimit 66 E + c :=
    (square_loss x (Surge.bare_bound hd) keep small).trans (Nat.add_le_add_right cut _)
  refine ⟨E,low,width,?_,?_,?_,?_,?_⟩ <;> intro e <;> subst E <;>
    exact bound.trans (Nat.add_le_add_right (by decide +kernel) _)

theorem loss_small {x : Fin 67} (hd : ∀ z, G.degree z ≤ 13) (hx : x ∈ live G univ) :
    (∑ y ∈ (highSet G).filter (Bare G x), debit (bareDegree G y)) ≤ 25 := by
    have lim : ((highSet G).filter (Bare G x)).card ≤ 5 :=
      (highBareContacts_le G x).trans (live_low hd hx)
    have h := sum_le_sum (s:=(highSet G).filter (Bare G x)) (fun y _ => show
      debit (bareDegree G y) ≤ 5 by unfold debit; split_ifs <;> decide)
    rw [sum_const,smul_eq_mul] at h
    omega

theorem delete_one (h4 : G.CliqueFree 4)
    (cap : ∀ T, Erdos151.Order67.Safe G T → T.card ≤ 13)
    (X : ∀ v, SharedRoot G v 13)
    (tiny : poolExcess G ≤ 15) {x} (hx : x ∈ live G univ)
    : 3*1284 ≤ Flow.afterLeaves X + 12*(5-bareDegree G x) ∧
    (bareDegree G x = 5 → (∑ y ∈ (highSet G).filter (Bare G x), debit (bareDegree G y)) ≤ 9 →
      3*1288 ≤ Flow.afterLeaves X ∨ Pair.total G .square ≤ 66) := by
  have top := loss_small
    (fun z => by simpa using cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G h4 z)) hx
  obtain ⟨_,le,width,_⟩ := debit_book h4 cap X tiny hx top
  refine ⟨by omega,?_⟩
  intro b small
  obtain ⟨_,lo,c,cut,_⟩ := debit_book h4 cap X tiny hx small
  omega

#print axioms delete_one
end Erdos151.Order67.G11.Frontier.Transfer
