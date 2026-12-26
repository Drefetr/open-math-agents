import WitnessOrder.TwelveRetained

/-!
# Upper bounds on effective payments

The light clients at an eleven have degree at most two within
the client set. At a twelve the corresponding bound is three.
Loss of all clients then exceeds the edge budget.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


theorem clients_force_keep (k : Q.CliqueFree 4) (m : Minimal Q) (ok : Responds Q x)
    (small : Q.edgeFinset.card ≤ 109)
    (cases : (Q.degree x = 11 ∧ 7 ≤ (clients Q x).card) ∨
      (Q.degree x = 12 ∧ 10 ≤ (clients Q x).card)) :
    ∀ v ∈ Q.neighborFinset x, Nonempty (Kept Q (Q.neighborFinset x) v) := by
  let P := clients Q x
  have h := clients_sub Q x
  intro i hi
  obtain ⟨r⟩ := ok i hi
  by_cases e : x ∈ sites r.residual
  · exact r.kept e
  have bill := bill_of_missing k m r.sub r.sixty (h.trans (filter_subset _ _))
    ((r.no_light e).mono_left h) e
  rw [lossBill,card_neighborFinset_eq_degree] at bill
  have am (c : ℕ) (hi : Q.degree x ≤ c+9) : mass Q P ≤ P.card * (c : ℤ) := by
    apply link_mono
    intro y hy
    have := deg_mono Q h y
    have b := (mem_filter.mp hy).2
    unfold P at *
    omega
  unfold P at *
  rcases cases with ⟨d,up⟩|⟨d,up⟩
  · have := am 2 (by omega)
    omega
  · have := am 3 (by omega)
    omega

theorem middle_clients (k : Q.CliqueFree 4) (m : Minimal Q) (ok : Responds Q x)
    (small : Q.edgeFinset.card ≤ 109) :
    (Q.degree x = 11 → (clients Q x).card ≤ 6) ∧
    (Q.degree x = 12 → (clients Q x).card ≤ 9) := by
  have sub := card_le_card (clients_sub Q x)
  have sz := split_light k m (neighbors_in Q x)
  rw [card_neighborFinset_eq_degree] at sz
  constructor
  · intro d
    by_contra! high
    have := eleven_heavy k m d (clients_force_keep k m ok small (.inl ⟨d,high⟩))
    omega
  · intro d
    by_contra! high
    have := twelve_retained k m d (clients_force_keep k m ok small (.inr ⟨d,high⟩))
    omega

def strongFee (Q : SimpleGraph (Fin n)) (y : Fin n) : ℕ := if Q.degree y = 10 then 1 else 2

def strongDebit (Q : SimpleGraph (Fin n)) (y : Fin n) :=
  if 10 ≤ Q.degree y then (clients Q y).card * strongFee Q y else 0

theorem strong_debit {R : SimpleGraph (Fin 67)} {a : Fin 67}
    (k : R.CliqueFree 4) (m : Minimal R) (ok : Responds R a)
    (small : R.edgeFinset.card ≤ 109) (hi : 9 ≤ R.degree a) (top : R.degree a ≤ 15) :
    2*(strongDebit R a + 4) ≤ 11*wt R a := by
  have sub := card_le_card (clients_sub R a)
  have lim := card_le_card ((clients_sub R a).trans (filter_subset _ _))
  rw [card_neighborFinset_eq_degree] at lim
  have mid := middle_clients k m ok small
  unfold strongDebit strongFee wt
  by_cases ten : R.degree a = 10
  · have := ten_clients k m ok ten (by omega)
    rw [if_pos ten.ge,if_pos ten]
    omega
  have bound (d : R.degree a = 13) := twelve_thirteen k m ok (by omega) d.le (by omega)
  split_ifs <;> omega

end
end Erdos151.GeneralLower.Order27
