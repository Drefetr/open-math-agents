import General94Floors
import WitnessOrder.SharpDensity

/-!
# Witness profile at cap fifteen and order at least 94

For order 24 the only additional restriction used is the exterior
bound on links. Both incidence counts take place inside the actual
minimal witness.
-/
namespace Erdos151.GeneralLower.Order27

open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates
open PaidDeletion
open scoped Classical

noncomputable section

variable {n : ℕ} {Q K : SimpleGraph (Fin n)} {x y v : Fin n} {H A Z : Finset (Fin n)}


open Erdos151.Order67 SafeDensity

variable {G : SimpleGraph (Fin n)}

theorem cap13_on_small (lo : 94 ≤ n) (k : G.CliqueFree 4) (cap : graphCap G 15)
    (w : Witness G Q) (small : order Q ≤ 24) (x) :
    Q.degree x ≤ 13 := by
  let Y := univ \ sites Q
  let A := Q.neighborFinset x
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  have eight (i) (hi : i ∈ sites Q) := minimum (k.anti sub) w.2 hi
  have enough : 70 ≤ Y.card := by
    unfold Y
    rw [card_sdiff_of_subset (subset_univ _),sites_card,card_univ,Fintype.card_fin]
    omega
  have sep : Disjoint A Y := (sdiff_disjoint.mono_right (neighbors_in Q x)).symm
  obtain ⟨few,budget⟩ := exterior_load k cap sub eight (neighbors_in Q x) (Subset.refl _)
  have safe : Safe G A := safe_link k (neighbors_mono sub x)
  have size : A.card = Q.degree x := card_neighborFinset_eq_degree ..
  have high := DirectBand.cap_finset cap A safe
  by_contra! bad
  let h := 15-A.card
  have little : h ≤ 1 := by unfold h; omega
  obtain ⟨W,T,_,bound⟩ := exterior_family_seven (h := h) k cap safe sep
    (by unfold h; omega) few
  have room := (small_charge_seven k T.cap (by omega)).1
  have val : W.card ≤ 2 := by
    apply room.trans
    rcases show h = 0 ∨ h = 1 by omega with e|e <;> rw [e] <;> decide
  have score : credit7 h A (group G A Y) ≤ 30 := by
    simp only [credit7,allowance7,if_pos little,sum_const,smul_eq_mul]
    exact (Nat.mul_le_mul high (show h+1 ≤ 2 by omega)).trans (by decide)
  change load Q A + clipped G A Y ≤ 7*A.card at budget
  omega

theorem small_copy_cap {t : ℕ} {R : SimpleGraph (Fin t)} {d : ℕ}
    (l : Relabel.Labels Q R) (top : ∀ x ∈ sites Q, Q.degree x ≤ d)
    (i) (hi : i ∈ sites R) : R.degree i ≤ d := by
  obtain ⟨j,e⟩ := mem_sites.mp hi
  have he := l.degrees (l.down e)
  rw [l.right e,DirectBand.degree_eq,DirectBand.degree_eq] at he
  rw [← he]
  exact top _ (member (l.down e))

theorem twenty_four_at_24 (lo : 94 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 15) (w : Witness G Q) (size : order Q = 24) : 24 ≤ exc Q := by
  have sub : Q ≤ G := fun _ _ e => (w.1 e).1
  have free := k.anti sub
  have env := envelope94 (r := 1) k cap sub (fun _ hi => minimum free w.2 hi) (by omega)
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q (by omega) (by omega)
  have f := from_four (l.free free)
  have m := l.minimal w.2
  have top := small_copy_cap l (fun i _ => cap13_on_small lo k cap w size.le i)
  have top15 (i) (hi : i ∈ sites R) := (top i hi).trans (show 13 ≤ 15 by decide)
  have b := envelope_copy l env
  rw [l.exc_eq]
  rw [l.order_eq] at size
  by_contra! low
  have small : R.edgeFinset.card ≤ 107 := by rw [exc,Relabel.mass_size] at low; omega
  have actual (i) (hi : i ∈ sites R) : R.degree i ≤ 11 := by
    by_contra! tall
    have max := top i hi
    have t : load R (R.neighborFinset i) ≤ 1 := by
      have := (b i hi).1
      unfold limit94 at this
      split at this <;> omega
    have sz := split_light f m (neighbors_in R i)
    rw [card_neighborFinset_eq_degree] at sz
    have := heavy_load R (R.neighborFinset i)
    have := twelve_thirteen f m (responds67 f m top15 i) tall max (by omega)
    omega
  have h := ratio_thirteen f m actual (show Thin R by unfold Thin; omega) small
  rw [exc,Relabel.mass_size] at low h
  omega

theorem twenty_at_25 (k : G.CliqueFree 4)
    (cap : graphCap G 15) (w : Witness G Q) (size : order Q = 25) : 20 ≤ exc Q := by
  have free := k.anti (show Q ≤ G from fun _ _ e => (w.1 e).1)
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t := 67) Q (by omega) (by omega)
  have f := from_four (l.free free)
  have m := l.minimal w.2
  have top := small_copy_cap l (fun i _ => cap_witness_top k cap w i)
  rw [l.exc_eq]
  rw [l.order_eq] at size
  by_contra! low
  have small : R.edgeFinset.card ≤ 109 := by rw [exc,Relabel.mass_size] at low; omega
  have h := ratio_eleven f m top (show Thin R by unfold Thin; omega) small
  rw [exc,Relabel.mass_size] at low h
  omega

def excessAt (q : ℕ) : ℤ :=
  if q ≤ 24 then 24 else if q ≤ 25 then 20 else if q ≤ 27 then 18 else 16

theorem excessAt_anti : Antitone excessAt := by
  intro i j le
  unfold excessAt
  split_ifs <;> omega

theorem witness_profile (lo : 94 ≤ n) (k : G.CliqueFree 4)
    (cap : graphCap G 15) (w : Witness G Q) : excessAt (order Q) ≤ exc Q := by
  have low := floor24_of_cap15 lo k cap Q w
  unfold excessAt
  split_ifs with a b c
  · exact twenty_four_at_24 lo k cap w (by omega)
  · exact twenty_at_25 k cap w (by omega)
  · exact floor18_small k cap w low c
  exact witness_excess_sixteen k w (by omega)

end
end Erdos151.GeneralLower.Order27
