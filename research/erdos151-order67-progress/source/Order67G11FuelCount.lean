import Order67G11FuelCharge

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

theorem priced_double (hi : i ∈ S) :
    relief G v X ends i ≤ 2*Fuel.xx (row G v p X ends i) (loss G v p X i) := by
  have sub : relief G v X ends i ≤ chords G id (mates X ends i) := by
    refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
    by_cases b : Backed G v X ends x y
    · simp [b,b.1]
    · simp [b]
  by_cases bare : Bare G v i
  · have e := h.double_bound hi
    simp [Row.X,row,bare] at e
    exact le_trans (sub.trans e.le) (Nat.zero_le _)
  have m : i ∈ markedNbrs G v := mem_filter.mpr
    ⟨mem_univ _,(G.mem_neighborFinset _ _).mp hi,bare⟩
  obtain ⟨upper,off⟩ := h.bound i m
  have b := h.bare_sum hi
  have eq : bareDegree G i - loss G v p X i + loss G v p X i = bareDegree G i := by omega
  by_cases s : bareDegree G i + slots G v i ≤ 10
  · have z : bareDegree G i - loss G v p X i + slots G v i ≤ 10 := by omega
    have a := sub.trans (h.double_bound hi)
    simpa [Fuel.xx,Row.X,row,bare,eq,s,z] using a
  have none : chords G id (mates X ends i) = 0 := by
    apply chords_empty
    intro x hx y hy e
    have w (u t : V) (hu : u ∈ mates X ends i) (ht : t ∈ mates X ends i) (a : G.Adj u t) :
        i ∈ contactUTarget G v u :=
      (h.touch u (mem_filter.mp hu).1 i (mem_filter.mp hu).2).resolve_left
        (fun b => b.2 ⟨t,a.symm,h.touch_adj (mem_filter.mp ht).1 (mem_filter.mp ht).2⟩)
    exact off (by omega) x (h.rest_out (mem_filter.mp hx).1) y (h.rest_out (mem_filter.mp hy).1)
      (w _ _ hx hy e) (w _ _ hy hx e.symm) e
  exact le_trans (sub.trans none.le) (Nat.zero_le _)
theorem fuel_toll (hx : x ∈ mates X ends i) (hy : y ∈ mates X ends i)
    (diff : x ≠ y) (away : ¬Backed G v X ends x y)
    (apart : ¬G.Adj (p (opp ends i x)) (p (opp ends i y))) :
    1 ≤ toll G p ends i (opp ends i x) y + toll G p ends i (opp ends i y) x := by
  unfold toll
  rcases h.backed_payment hx hy diff away apart with t|t
  · rw [if_pos ⟨(mem_filter.mp hy).2,(h.forced_adj hx).symm,t,_,h.both hy,apart⟩]
    omega
  · have b : i ∈ ends x ∧ G.Adj (p (opp ends i y)) (p i) ∧
        G.Adj (p (opp ends i y)) x ∧ ∃ k ∈ ends x, ¬G.Adj (p (opp ends i y)) (p k) :=
      ⟨(mem_filter.mp hx).2,(h.forced_adj hy).symm,t,_,h.both hx,fun e => apart e.symm⟩
    rw [if_pos b]
    omega

theorem count_fuel (hi : i ∈ S) :
    let w := row G v p X ends i
    4*(w.d*(w.d+1)/2+w.r) ≤ 4*w.C+2*relief G v X ends i+
      4*(∑ j ∈ S, ∑ y ∈ X, toll G p ends i j y) + 4*(w.d+w.r) := by
  intro w
  let T := mates X ends i
  let f (x) := p (opp ends i x)
  let pay (x y) := toll G p ends i (opp ends i x) y
  have one (x) (hx : x ∈ T) (y) (hy : y ∈ T) :
      1 ≤ (if y=x then 1 else 0) + (if Backed G v X ends x y then 1 else 0) +
        (if G.Adj (f x) (f y) then 1 else 0) + pay x y + pay y x := by
    by_cases a : y=x
    · rw [if_pos a]; omega
    by_cases b : Backed G v X ends x y
    · rw [if_pos b]; omega
    by_cases c : G.Adj (f x) (f y)
    · rw [if_pos c]; omega
    rw [if_neg a, if_neg b,if_neg c]
    simpa only [zero_add] using h.fuel_toll hx hy (Ne.symm a) b c
  have b := sum_le_sum (s := T) fun x hx => sum_le_sum (one x hx)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,mul_one] at b
  have diag : (∑ x ∈ T, ∑ y ∈ T, if y=x then 1 else 0)=T.card := by simp
  rw [diag, sum_comm (f := fun x y => pay y x)] at b
  change w.d*w.d ≤ w.d + relief G v X ends i + chords G f T +
    (∑ x ∈ T, ∑ y ∈ T, pay x y) + ∑ x ∈ T, ∑ y ∈ T, pay x y at b
  have s : T.image (opp ends i) ⊆ S := image_subset_iff.mpr fun _ hx => (h.pair hx).2.2
  have u : (∑ x ∈ T, ∑ y ∈ T, pay x y) ≤ ∑ j ∈ S, ∑ y ∈ X, toll G p ends i j y := by
    refine le_trans ?_ (sum_le_sum_of_subset (f:=fun j => ∑ y ∈ X, toll G p ends i j y) s)
    rw [sum_image (h.opposite_inj i)]
    exact sum_le_sum fun _ _ => sum_le_sum_of_subset (filter_subset _ _)
  have c : chords G f T ≤ 2*w.C := h.private_bound hi
  rw [Nat.mul_add w.d w.d 1,mul_one]
  omega


theorem both_charges :
    let W := row G v p X ends
    let L := loss G v p X
    (∑ i ∈ S, (4*((W i).d*((W i).d+1)/2+(W i).r)+2*(W i).v+6*(W i).r))
      ≤ 624 + ∑ i ∈ S, (4*(W i).C+2*Fuel.xx (W i) (L i)+2*Fuel.yy (W i) (L i)) := by
  dsimp only
  have size : (S).card = 13 := h.cardS
  have lo := sum_le_sum (s:=S) fun i hi => h.count_fuel hi
  have pay := h.fees
  have room := sum_le_sum (s:=S) fun j hj => h.degree_room hj
  have c₁ := sum_le_sum (s:=S) fun i hi => h.priced_double hi
  have c₂ := h.relief_total
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size,row] at lo pay room c₁ c₂ ⊢
  omega

end Assignment
end Erdos151.Order67.G11.PrivatePath
