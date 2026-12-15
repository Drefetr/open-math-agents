import Order67G11PrivateFees
import Order67G11PrivateBounds
import Order67G11PrivateLoss

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67


variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
    {i j k x y z : V}
local notation "S" => G.neighborFinset v

namespace Assignment
variable (h : Assignment G v p X ends)
include h


theorem count_at (hi : i ∈ S) :
    let w := row G v p X ends i
    4*(w.d*(w.d+1)/2+w.r) ≤ 4*w.C+4*w.X+
      4*(∑ j ∈ S, ∑ y ∈ X, toll G p ends i j y) + 4*(w.d+w.r) := by
  intro w
  let T := mates X ends i
  let f (x) := p (opp ends i x)
  let pay (x y) := toll G p ends i (opp ends i x) y
  have one (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      1 ≤ (if y=x then 1 else 0) + (if G.Adj x y then 1 else 0) +
        (if G.Adj (f x) (f y) then 1 else 0) + pay x y + pay y x := by
    by_cases a : y=x
    · rw [if_pos a]; omega
    by_cases b : G.Adj x y
    · rw [if_pos b]; omega
    by_cases c : G.Adj (f x) (f y)
    · rw [if_pos c]; omega
    rw [if_neg a, if_neg b,if_neg c]
    simpa only [zero_add] using h.toll_cover hx hy (Ne.symm a) b c
  have b := sum_le_sum (s := T) fun x hx => sum_le_sum (one x hx)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at b
  have diag : (∑ x ∈ T, ∑ y ∈ T, if y=x then 1 else 0)=T.card := by simp
  rw [diag, sum_comm (f := fun x y => pay y x)] at b
  change w.d*w.d ≤ w.d + chords G id T + chords G f T +
    (∑ x ∈ T, ∑ y ∈ T, pay x y) + ∑ x ∈ T, ∑ y ∈ T, pay x y at b
  have s : T.image (opp ends i) ⊆ S := image_subset_iff.mpr fun _ hx => (h.pair hx).2.2
  have u : (∑ x ∈ T, ∑ y ∈ T, pay x y) ≤ ∑ j ∈ S, ∑ y ∈ X, toll G p ends i j y := by
    refine le_trans ?_ (sum_le_sum_of_subset (f:=fun j => ∑ y ∈ X, toll G p ends i j y) s)
    rw [sum_image (h.opposite_inj i)]
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset (filter_subset _ _)
  have c : chords G f T ≤ 2*w.C := h.private_bound hi
  have a : chords G id T ≤ 2*w.X := h.double_bound hi
  rw [Nat.mul_add w.d w.d 1,mul_one]
  omega

theorem upper :
    let W := row G v p X ends
    (∑ i ∈ S, (4*((W i).d*((W i).d+1)/2+(W i).r)+2*(W i).v))
      ≤ 624 + ∑ i ∈ S, (4*(W i).C+4*(W i).X) := by
  dsimp only
  have size : (S).card = 13 := by rw [G.card_neighborFinset_eq_degree,h.size]
  have lo := sum_le_sum (s:=S) fun i hi => h.count_at hi
  have pay := h.fees
  have room := sum_le_sum (s:=S) fun j hj => h.degree_room hj
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size,row] at lo pay room ⊢
  omega

end Assignment

theorem impossible_assignment (h : Assignment G v p X ends) (zero : Repair.excess G v = 0) : False := by
  have size : (S).card = 13 := by rw [G.card_neighborFinset_eq_degree,h.size]
  have loss := h.losses
  have use := h.usable
  have pair := h.sum_pairs
  have cnt := card_le_card h.rest
  rw [card_sdiff_of_subset h.priv_image,card_image_of_injOn h.priv_inj,
    h.cardS,coverOutsiders_card,h.size] at cnt
  exact impossible S (row G v p X ends) size (fun _ hi => h.row_valid hi)
    (by omega) (by omega) h.sum_hidden h.upper

#print axioms impossible_assignment
end Erdos151.Order67.G11.PrivatePath
