import order67_lean.master.NineCost30
import order67_lean.master.NineBudget22

/-! Test a cheap upper bound first. If it fails, check the two prices
on the same large-neighbour mask and the same set of closed starts. -/
namespace Erdos151.Order67.Master.Thirty
open Reduction Exterior41 PathRank Price30
open private fast fast_eq from order67_lean.pathrank.SeedSlack
variable {Q : Host} {x : V} {g : Group} {m t : Nat}

def peak (big : Bool) (p j : Nat) := max (max (fee9 big p j 0) (fee9 big p j 1))
  (max (fee9 big p j 2) (max (fee9 big p j 3) (fee9 big p j 4)))

private theorem upper (big : Bool) (p j k : Nat) : fee9 big p j k ≤ peak big p j := by
  have last (hk : 4 ≤ k) : fee9 big p j k = fee9 big p j 4 := by
    have a : k ≠ 0 := by omega
    have b : k ≠ 1 := by omega
    have c : k ≠ 2 := by omega
    have d : k ≠ 3 := by omega
    simp [fee9,a,b,c,d]
  have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ 4 ≤ k := by omega
  unfold peak
  rcases cases with rfl|rfl|rfl|rfl|h
  · exact le_trans (le_max_left ..) (le_max_left ..)
  · exact le_trans (le_max_right ..) (le_max_left ..)
  · exact le_trans (le_max_left ..) (le_max_right ..)
  · exact le_trans (le_trans (le_max_left ..) (le_max_right ..)) (le_max_right ..)
  rw [last h]
  exact le_trans (le_trans (le_max_right ..) (le_max_right ..)) (le_max_right ..)

noncomputable def top9 (big : Bool) (g : Group) (m : Nat) (i : Fin g.rows.length) : Int :=
  if m.testBit i.val then 0 else
    let r := g.rows.get i
    peak big (fast g.rows.length r) (fast g.rows.length (r &&& m))

noncomputable def ceiling (big : Bool) (g : Group) (m : Nat) :=
  ((List.finRange g.rows.length).map (top9 big g m)).sum

theorem bounded (big : Bool) (g : Group) (m t : Nat) :
    cost big g m t ≤ ceiling big g m := by
  have h (i : Fin g.rows.length) : part9 big g m t i ≤ top9 big g m i := by
    simp only [part9,top9,fast_eq]
    split
    · exact Int.le_refl _
    exact upper ..
  unfold cost ceiling
  induction List.finRange g.rows.length with
  | nil => exact Int.le_refl _
  | cons i l ih => exact Int.add_le_add (h i) ih

noncomputable def charge (big : Bool) (g : Group) (m t : Nat) : Int :=
  ((List.finRange g.rows.length).map fun i =>
    if m.testBit i.val then 0 else
      let r := g.rows.get i
      fee9 big (fast g.rows.length r) (fast g.rows.length (r &&& m)) (fast g.rows.length (r &&& t))).sum

theorem charge_eq (big : Bool) (g : Group) (m t : Nat) :
    charge big g m t = cost big g m t := by
  simp only [charge,cost,fast_eq]
  rfl

noncomputable def test (g : Group) (m t : Nat) : Bool :=
  let I := List.finRange g.rows.length
  let p := (I.filter (NineStart.start g m t)).length
  let e := 262 + g.ordered - 2*(I.map (SmallStar.low g m)).sum
  let combined := 262 + g.ordered - 2*(I.map (NineStart.debit g m t)).sum
  decide (5 ≤ p ∧ e ≤ 138 ∧ combined ≤ 10*(p : Int)+132)

theorem budget (k : K4Free Q) (minQ : Minimal Q) (a : Chart Q x g m)
    (tot : twice Q = 262) (ok : test g m t = true) :
    5 ≤ count (NineStart.startsAt a t) ∧ edges (cut Q (PathRank.residual Q x)) ≤ 69 ∧
      edges (cut Q (PathRank.residual Q x)) + mass Q (NineStart.startsAt a t) (PathRank.residual Q x) ≤
        5*(count (NineStart.startsAt a t) : Int)+66 := by
  have b := SmallStar.budget k minQ a
  have c := NineStart.charged k minQ a t
  unfold test at ok
  simp only [NineStart.counted a t,decide_eq_true_eq] at ok
  omega

end Erdos151.Order67.Master.Thirty
