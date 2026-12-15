import Order67G11TideLegal
import Order67G11Slope

/-! Minimize the residual shortfall after subtracting the internal
degree excess. Both are measured on the same live vertices. -/
namespace Erdos151.Order67.G11Core.Tide
open Finset SimpleGraph G11 Generalisation12.Luna
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {R : Finset (Fin 67)} {u : Nat}

theorem price_step {x : Fin 67} (hx : x ∈ live G R) (sub : quiet G ⊆ R) :
    3*residualW G (R.erase x) + leafWidth G R +
        3*(36-4*(5-residualBare G R x)+2*(insideMarked G (live G R) x-8)) ≤
      3*residualW G R + leafWidth G (R.erase x) := by
  have marked := leafWidth_erase_live hx sub
  have ord := insideMarked_mono G (live_subset G R) x
  have lower := live_degree hx
  have step := residualW_step G R (live_subset G R hx)
  rw [induced_partition] at step
  unfold residualBare at *
  omega

private theorem bounded_offers {r t e u d : Nat} (hr : r ≤ 2) (hu : d ≤ u) :
    dynamicCount r t (min t (min u e)) e ≤ dynamicCount r t d e := by
  rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with rfl|rfl|rfl <;>
    norm_num [dynamicCount] <;> omega

theorem choose_step (hd : ∀ z, G.degree z ≤ 13)
    (hu : (densePool G univ).card ≤ u) {P : Nat → Nat → Nat → Prop}
    (h : Rule u (live G R).card (liveExcess G R) (liveDebt G R) P) :
    ∃ x ∈ live G R, ∃ q y r, q ≤ insideMarked G (live G R) x - 8 ∧
      y = 5 - residualBare G R x ∧ r+1 ≤ (live G R \ live G (R.erase x)).card ∧ P q y r := by
  rcases h with ⟨a,b,m,h,z,bad,hit⟩|⟨r,k,hr,pos,size,enough⟩|⟨r,k,hr,pos,size,enough⟩
  · exact slope_select_offset hd hu le_rfl bad (by rw [add_comm (a * _)] at hit; exact hit)
  · exact slope_r_select hd hu le_rfl hr pos size enough
  let A := internalOffers G R r
  have many : k ≤ A.card := by
    refine le_trans ?_ (dynamicCount_le G R hd hr)
    exact size.trans (bounded_offers hr hu)
  let y := fun x => 5 - residualBare G R x
  let q := fun x => insideMarked G (live G R) x - 8
  let gap := fun x => y x - q x
  obtain ⟨x,hx,least⟩ := exists_min_image A gap (card_pos.mp (pos.trans_le many))
  have member : A ⊆ live G R := filter_subset _ _
  obtain ⟨qy,y5⟩ := live_cost_le hd (member hx)
  refine ⟨x,member hx,q x,y x,r,le_rfl,rfl,internal_loss hx,enough _ _ qy y5 ?_⟩
  have total : (∑ v ∈ live G R, gap v) + liveExcess G R = liveDebt G R := by
    unfold liveExcess liveDebt
    rw [← sum_add_distrib]
    exact sum_congr rfl fun v hv => Nat.sub_add_cancel (live_cost_le hd hv).1
  apply (Nat.le_div_iff_mul_le pos).mpr
  change gap x * k ≤ _
  calc
    _ ≤ gap x * A.card := Nat.mul_le_mul_left _ many
    _ = ∑ _v ∈ A, gap x := by rw [sum_const,smul_eq_mul,mul_comm]
    _ ≤ ∑ v ∈ A, gap v := sum_le_sum least
    _ ≤ ∑ v ∈ live G R, gap v := sum_le_sum_of_subset member
    _ ≤ liveDebt G R - liveExcess G R := by omega

#print axioms price_step
#print axioms choose_step
end Erdos151.Order67.G11Core.Tide
