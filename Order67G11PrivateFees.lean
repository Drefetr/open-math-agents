import Order67G11PrivateWedge
import Order67G11PrivateRows

namespace Erdos151.Order67.G11.PrivatePath
open Finset SimpleGraph G12
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {v : V} {p : V → V} {X : Finset V} {ends : V → Finset V}
    {i j k x y z : V}
local notation "S" => G.neighborFinset v


noncomputable def toll (G : SimpleGraph V) (p : V → V) (ends : V → Finset V)
    (i j y : V) : Nat :=
  if i ∈ ends y ∧ G.Adj (p j) (p i) ∧ G.Adj (p j) y ∧
    (∃ k ∈ ends y, ¬G.Adj (p j) (p k)) then 1 else 0

noncomputable def coin (G : SimpleGraph V) (p : V → V) (ends : V → Finset V)
    (j y : V) : Nat :=
  if G.Adj (p j) y ∧ (∀ i ∈ ends y, ¬G.Adj (p j) (p i)) then 1 else 0

namespace Assignment
variable (h : Assignment G v p X ends)
include h

theorem toll_le (hy : y ∈ X) (j : V) :
    (∑ i ∈ S, toll G p ends i j y) + coin G p ends j y ≤
      if G.Adj (p j) y then 1 else 0 := by
  unfold coin toll
  by_cases a : G.Adj (p j) y
  · by_cases m : ∀ i ∈ ends y, ¬G.Adj (p j) (p i)
    · have e (i) : ¬ (i ∈ ends y ∧ G.Adj (p j) (p i)) := fun e => m i e.1 e.2
      simp [a,← and_assoc,e]
      split <;> omega
    simp only [a,m,and_false,if_false,if_true,add_zero,← card_filter]
    apply card_le_one.mpr
    intro i hi i' hi'
    obtain ⟨_,s,b,_,k,hk,neg⟩ := mem_filter.mp hi
    obtain ⟨_,s',b',_⟩ := mem_filter.mp hi'
    obtain ⟨l,r,_,e⟩ := card_eq_two.mp (h.two y hy)
    rw [e] at s s' hk
    simp only [mem_insert,mem_singleton] at s s' hk
    grind
  · simp [a]

theorem coin_budget (hy : y ∈ X) :
    (∑ i ∈ S, if y ∈ single G v p X ends i then 1 else 0) ≤
      2 * ∑ j ∈ S, coin G p ends j y := by
  rw [← card_filter]
  let F := (S).filter fun i => y ∈ single G v p X ends i
  rcases F.eq_empty_or_nonempty with e|⟨i,hi⟩
  · exact le_trans (show F.card ≤ 0 by simp [e]) (Nat.zero_le _)
  have s : F ⊆ ends y := fun a ha => (mem_filter.mp (mem_filter.mp (mem_filter.mp ha).2).1).2
  have count := (card_le_card s).trans (h.two y hy).le
  obtain ⟨ix,a⟩ := mem_filter.mp (mem_filter.mp hi).2
  obtain ⟨k,hk⟩ := card_eq_one.mp a
  obtain ⟨ks,ky,ki,kj⟩ := h.unique_payment hy (mem_filter.mp ix).2 (h.both ix)
    (h.pair ix).2.1 hk
  have le : 1 ≤ ∑ j ∈ S, coin G p ends j y := by
    refine le_trans ?_ (single_le_sum (f := fun j => coin G p ends j y)
      (fun _ _ => Nat.zero_le _) ks)
    unfold coin
    rw [if_pos ⟨ky,by rw [(h.pair ix).1];simpa using And.intro ki kj⟩]
  exact count.trans (by omega)

theorem fees :
    2*(∑ i ∈ S, ∑ j ∈ S, ∑ y ∈ X, toll G p ends i j y) +
      (∑ i ∈ S, (single G v p X ends i).card) ≤
      2*∑ j ∈ S, (X.filter (G.Adj (p j))).card := by
  have c := sum_le_sum fun y hy => h.coin_budget (y:=y) hy
  have each (j : V) (_ : j ∈ S) := sum_le_sum (s:=X) fun y hy => h.toll_le hy j
  have b := sum_le_sum each
  rw [sum_comm,← mul_sum,sum_comm (s:=X) (t:=S) (f:=fun y j => coin G p ends j y)] at c
  have eq (i) : (∑ y ∈ X, if y ∈ single G v p X ends i then 1 else 0) =
      (single G v p X ends i).card := by
    rw [← card_filter,filter_mem_eq_inter,inter_eq_right.mpr
      (show single G v p X ends i ⊆ X from (filter_subset _ _).trans (filter_subset _ _))]
  simp_rw [eq] at c
  simp only [sum_add_distrib,← card_filter] at b
  have flip (j) : (∑ y ∈ X, ∑ i ∈ S, toll G p ends i j y) =
      ∑ i ∈ S, ∑ y ∈ X, toll G p ends i j y := sum_comm
  simp_rw [flip] at b
  rw [sum_comm] at b
  refine (Nat.add_le_add_left c _).trans ?_
  rw [← mul_add]
  exact Nat.mul_le_mul_left 2 b

theorem toll_cover (hx : x ∈ mates X ends i) (hy : y ∈ mates X ends i)
    (diff : x ≠ y) (away : ¬G.Adj x y)
    (apart : ¬G.Adj (p (opp ends i x)) (p (opp ends i y))) :
    1 ≤ toll G p ends i (opp ends i x) y + toll G p ends i (opp ends i y) x := by
  unfold toll
  rcases h.path_payment hx hy diff away apart with t|t
  · rw [if_pos ⟨(mem_filter.mp hy).2,(h.forced_adj hx).symm,t,_,h.both hy,apart⟩]
    omega
  · have b : i ∈ ends x ∧ G.Adj (p (opp ends i y)) (p i) ∧
        G.Adj (p (opp ends i y)) x ∧ ∃ k ∈ ends x, ¬G.Adj (p (opp ends i y)) (p k) :=
      ⟨(mem_filter.mp hx).2,(h.forced_adj hy).symm,t,_,h.both hx,fun e => apart e.symm⟩
    rw [if_pos b]
    omega

end Assignment
end Erdos151.Order67.G11.PrivatePath
