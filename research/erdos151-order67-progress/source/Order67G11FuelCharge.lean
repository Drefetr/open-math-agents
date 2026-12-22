import Order67G11FuelRoom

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

private theorem one_backing (hx : x ∈ X) (hy : y ∈ X) :
    (∑ i ∈ S, if x ∈ mates X ends i ∧ y ∈ mates X ends i ∧ Backed G v X ends x y then 1 else 0)
    ≤ ∑ i ∈ S, if x ∈ reserve G X ends i ∧ y ∈ reserve G X ends i ∧ G.Adj x y then 1 else 0 := by
  rw [← card_filter,← card_filter]
  by_cases b : Backed G v X ends x y
  · obtain ⟨adj,a,ha,ax,ay⟩ := b
    refine le_trans ?_ (show 1 ≤ _ from card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,ax,ay,adj⟩⟩)
    apply card_le_one.mpr
    intro i hi j hj
    by_contra ne
    have e (z : V) (hz : z ∈ X) (iz : z ∈ mates X ends i) (jz : z ∈ mates X ends j) :
        ends z = {i,j} := by
      symm
      apply eq_of_subset_of_card_le
      · exact insert_subset (mem_filter.mp iz).2 (singleton_subset_iff.mpr (mem_filter.mp jz).2)
      · rw [h.two _ hz,card_eq_two.mpr ⟨i,j,ne,rfl⟩]
    obtain ⟨_,ix,iy,_⟩ := mem_filter.mp hi
    obtain ⟨_,jx,jy,_⟩ := mem_filter.mp hj
    exact adj.ne (h.unique hx hy ((e x hx ix jx).trans (e y hy iy jy).symm))
  · simp [b]

omit h in
private theorem chord_expand (T : Finset V) (sub : T ⊆ X) (Q : V → V → Prop)
    [DecidableRel Q] :
    (∑ x ∈ T, ∑ y ∈ T, if Q x y then 1 else 0) =
    ∑ x ∈ X, ∑ y ∈ X, if x ∈ T ∧ y ∈ T ∧ Q x y then 1 else 0 := by
  have eq : X.filter (· ∈ T) = T := by rw [filter_mem_eq_inter,inter_eq_right.mpr sub]
  have z (x : V) (_ : x ∈ X) :
      (∑ y ∈ X, if x ∈ T ∧ y ∈ T ∧ Q x y then 1 else 0) =
      if x ∈ T then ∑ y ∈ T, if Q x y then 1 else 0 else 0 := by
    by_cases hx : x ∈ T
    · simp only [hx,true_and,if_true,← card_filter]
      congr 1
      ext y
      simp only [mem_filter]
      exact ⟨fun a => a.2,fun a => ⟨sub a.1,a⟩⟩
    · simp [hx]
  rw [sum_congr rfl z,← sum_filter,eq]

theorem relief_total :
    (∑ i ∈ S, relief G v X ends i) + 6*(∑ i ∈ S, (row G v p X ends i).r) ≤
      2*∑ i ∈ S, Fuel.yy (row G v p X ends i) (loss G v p X i) := by
  refine le_trans (Nat.add_le_add ?_ le_rfl) h.reserve_total
  have cmp := sum_le_sum (s:=X) fun x hx =>
    sum_le_sum (s:=X) fun y hy => h.one_backing hx hy
  have p₁ (i : V) := chord_expand (mates X ends i) (show mates X ends i ⊆ X from filter_subset _ _)
    (Backed G v X ends)
  have p₂ (i : V) := chord_expand (reserve G X ends i)
    (show reserve G X ends i ⊆ X from filter_subset _ _) G.Adj
  simp only [relief,chords,id_eq,p₁,p₂]
  rw [sum_comm,sum_comm (s:=S) (t:=X)]
  simp_rw [sum_comm (s:=S) (t:=X)]
  exact cmp

end Assignment
end Erdos151.Order67.G11.PrivatePath
