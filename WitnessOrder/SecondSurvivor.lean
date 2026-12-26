import WitnessOrder.SharpDebits

/-!
# Two survivors in every eight-link response

A singleton would leave at most ten edges among the seven lost
positions. Another selection certifies that one of those positions
has positive weight.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


variable {R : SimpleGraph (Fin 67)} {a : Fin 67}

theorem two_survive (k : R.CliqueFree 4) (m : Minimal R)
    (d : R.degree a = 8) (small : R.edgeFinset.card ≤ 107)
    (out : Outcomes R (R.neighborFinset a)) (surv : Survives R (R.neighborFinset a))
    (i) (hi : i ∈ R.neighborFinset a) :
    ∃ A, Stable R (R.neighborFinset a) A ∧ 2 ≤ A.card ∧ i ∉ A := by
  let H := R.neighborFinset a
  have size : H.card = 8 := (card_neighborFinset_eq_degree ..).trans d
  change Outcomes R H at out
  rcases out i hi with kept|⟨A,s,miss,bill⟩
  · obtain ⟨r⟩ := kept
    have := r.few
    omega
  refine ⟨A,s,?_,miss⟩
  have upper : mass R H ≤ 24 := (eight_profile k m d).1
  have := card_sdiff_add_card_eq_card s.sub
  rw [lossBill] at bill
  by_contra! few
  have one : A.card = 1 := by
    by_contra bad
    have z : A = ∅ := card_eq_zero.mp (by omega)
    rw [z,sdiff_empty] at bill
    omega
  obtain ⟨v,rfl⟩ := card_eq_one.mp one
  have hv : v ∈ H := s.sub (mem_singleton_self _)
  rw [sdiff_singleton_eq_erase] at bill
  have e := mass_erase R hv
  rw [valence] at e
  have lower : 2 ≤ degIn R H v := two_link m a v hv
  have := card_erase_add_one hv
  obtain ⟨B,t,⟨y,hy⟩,no⟩ := surv v hv
  obtain ⟨u,z⟩ := mem_filter.mp (t.heavy_sub hy)
  have positive : 0 < (heavy R (H.erase v)).card :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => no (eq ▸ hy),u⟩,z⟩⟩
  have := heavy_load R (H.erase v)
  omega


end
end Erdos151.GeneralLower.Order27
