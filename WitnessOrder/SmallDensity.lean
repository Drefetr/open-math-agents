import WitnessOrder.Density

/-!
# Density through support order 27

The padding to 67 positions is temporary. The degree cap is needed
to apply the twelve-position prescription bound.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


theorem density_through_27 (k : Q.CliqueFree 4) (m : Minimal Q)
    (top : ∀ i ∈ sites Q, Q.degree i ≤ 15) (pos : 0 < order Q) (small : order Q ≤ 27) :
    2 * (order Q : ℤ) < 3 * exc Q := by
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q pos (by omega)
  have cap (i) (h : i ∈ sites R) : R.degree i ≤ 15 := by
    obtain ⟨j,e⟩ := mem_sites.mp h
    have he := l.degrees (l.down e)
    rw [l.right e,DirectBand.degree_eq,DirectBand.degree_eq] at he
    rw [← he]
    exact top _ (member (l.down e))
  rw [l.order_eq,l.exc_eq]
  rw [l.order_eq] at pos small
  by_contra! low
  have thin : Thin R := by
    rw [exc,Relabel.mass_size] at low
    unfold Thin
    omega
  exact (thin_density (from_four (l.free k)) (l.minimal m) thin cap pos).not_ge low

variable {G : SimpleGraph (Fin n)}

theorem cap_witness_top (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) (i) : Q.degree i ≤ 15 := by
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  apply (degree_le_of_le sub).trans
  rw [← DirectBand.degree_eq]
  exact graphDegree_le_of_cap k cap i

theorem twenty_at_27 (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) (q : order Q = 27) : 20 ≤ exc Q := by
  have d := density_through_27 (Q := Q) (k.anti (fun _ _ e => (w.1 e).1)) w.2
    (fun i _ => cap_witness_top k cap w i) (by omega) q.le
  rw [exc,Relabel.mass_size] at d ⊢
  omega


end
end Erdos151.GeneralLower.Order27
