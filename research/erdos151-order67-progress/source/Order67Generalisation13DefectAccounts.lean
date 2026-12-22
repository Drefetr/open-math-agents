import Order67Generalisation13RootContacts
import Mathlib.Combinatorics.Enumerative.DoubleCounting

/-! Count private vertices in the addable pool and combine the two outsider deficits. -/
namespace Erdos151.Order67.G13
open Finset SimpleGraph
open scoped Classical

theorem pool_degree_defects (G : Graph) {R A : Finset (Fin 67)} (hA : A ⊆ R)
    (hInd : G.IsIndepSet A)
    (hMax : ∀ x ∈ R \ A, ∃ a ∈ A, G.Adj a x) :
    2 * (R.card-A.card) ≤ (∑ a ∈ A,(R.filter (G.Adj a)).card) +
      (∑ a ∈ A,((R \ A).filter fun x => G.Adj a x ∧ (A.filter fun z => G.Adj z x).card=1).card) := by
  classical
  let T := R \ A
  let f (x : Fin 67) := (A.filter fun z => G.Adj z x).card
  have hRow (a : Fin 67) (ha : a∈A) : R.filter (G.Adj a) = T.filter (G.Adj a) := by
    ext x
    simp only [T,mem_filter,mem_sdiff]
    exact ⟨fun h => ⟨⟨h.1,fun hx => hInd ha hx h.2.ne h.2⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  have sumR : (∑ a ∈ A,(R.filter (G.Adj a)).card) = ∑ x ∈ T,f x := by
    rw [sum_congr rfl (fun a ha => congrArg card (hRow a ha))]
    simp only [f,card_filter]
    exact sum_comm
  have sumP : (∑ a ∈ A,(T.filter fun x => G.Adj a x ∧ f x=1).card) =
      ∑ x ∈ T,if f x=1 then 1 else 0 := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x hx
    by_cases he : f x=1
    · rw [if_pos he]
      simp only [he,and_true]
      simpa only [f,card_filter] using he
    · simp [he]
  change _ ≤ _ + ∑ a ∈ A,(T.filter fun x => G.Adj a x ∧ f x=1).card
  rw [sumR,sumP,←sum_add_distrib]
  have he := sum_le_sum (s:=T) (f:=fun _ => 2) (g:=fun x => f x+(if f x=1 then 1 else 0))
    (fun x hx => by
      obtain ⟨a,ha,he⟩ := hMax x hx
      have hp : 0<f x := card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,he⟩⟩
      split <;> omega)
  simpa [T,card_sdiff_of_subset hA,Nat.mul_comm] using he

theorem lower_of_defect_accounts {d a r meet miss u o D contacts : Nat}
    (hd : 8≤d) (hd13 : d≤13) (ha : a+d≤13) (har : a≤r)
    (pool : 2*(r-a)≤D+u) (capacity : D+o+meet≤13*a)
    (privateBound : u ≤ o + (if a+d=13 then 0 else a))
    (groups : miss≤d*(14-d-a)) (defects : 2*(66-d)≤contacts+2*r+meet+miss) :
    12*d≤contacts+63 := by
  by_cases hs : a+d=13
  · rw [if_pos hs] at privateBound
    interval_cases d <;> omega
  · rw [if_neg hs] at privateBound
    interval_cases d <;> omega

#print axioms pool_degree_defects
#print axioms lower_of_defect_accounts
end Erdos151.Order67.G13