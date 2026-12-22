import Order67G11CoreExcessHeavy

/-! The rank lower bound spends three units of link score per incident
edge. A pair of degree-nine vertices cannot meet it. -/
namespace Erdos151.Order67.G11Core.Excess
open Finset SimpleGraph
open scoped Classical
variable {n : Nat} {G Q : SimpleGraph (Fin n)} {v x y a b : Fin n}

theorem hubs_exist (cert : Certificates) (core : Critical G Q) (mx : ∀ x, Q.degree x ≤ 9)
    (small : 2 * Q.edgeFinset.card < 8 * (active Q).card + 4) :
    ∃ a b, Hubs G Q a b := by
  let H := (active Q).filter (fun x => 9 ≤ Q.degree x)
  have total : ∑ x ∈ active Q, Q.degree x = ∑ x ∈ active Q,
      (8 + if 9 ≤ Q.degree x then 1 else 0) := by
    apply sum_congr rfl
    intro x hx
    have := core.positive x hx
    have := mx x
    split <;> omega
  rw [sum_degree_active,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,
    sum_const,smul_eq_mul,mul_one] at total
  obtain ⟨v,hv,dv⟩ := core.large
  have pos : 0 < H.card := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,dv⟩⟩
  have two : H.card = 2 := by unfold H at *; omega
  obtain ⟨a,b,ne,e⟩ := card_eq_two.mp two
  have deg (x) (hx : x ∈ H) : Q.degree x = 9 := le_antisymm (mx x) (mem_filter.mp hx).2
  refine ⟨a,b,core,⟨cert⟩,ne,deg a (by rw [e]; simp),deg b (by rw [e]; simp),?_⟩
  intro v hv p q
  have out : ¬9 ≤ Q.degree v := fun d => by
    have mem : v ∈ H := mem_filter.mpr ⟨hv,d⟩
    simp [e,p,q] at mem
  have := core.positive v hv
  omega

namespace Hubs
variable (h : Hubs G Q a b)
include h

theorem split_sum (f : Fin n → Nat) :
    ∑ x ∈ active Q, f x = f a + f b + ∑ x ∈ active Q \ {a,b}, f x := by
  have sub : ({a,b} : Finset _) ⊆ active Q := by
    exact insert_subset h.act (singleton_subset_iff.mpr h.swap.act)
  rw [← sum_sdiff sub,add_comm]
  simp [h.ne]

theorem totals :
    ∃ r : Nat, 27+27+24*(active Q \ {a,b}).card ≤ 6*r ∧
      score Q a + score Q b + (∑ x ∈ active Q \ {a,b}, score Q x) = 6*r := by
  obtain ⟨r,ge,eq⟩ := score_total h.core
  rw [h.split_sum] at eq
  refine ⟨r,?_,eq⟩
  have dd := sum_degree_active Q
  rw [h.split_sum,h.da,h.db] at dd
  have light : ∑ x ∈ active Q \ {a,b}, Q.degree x = ∑ _x ∈ active Q \ {a,b}, 8 := by
    apply sum_congr rfl
    intro x hx
    simp only [mem_sdiff,mem_insert,mem_singleton,not_or] at hx
    exact h.rest x hx.1 hx.2.1 hx.2.2
  rw [light,sum_const,smul_eq_mul] at dd
  omega

theorem nonadj (ab : ¬Q.Adj a b) : False := by
  let S := active Q \ {a,b}
  have ca := h.separate ab
  have cb := h.swap.separate (fun t => ab t.symm)
  have flip : Charged Q b a = Charged Q a b := by
    funext v
    simp only [Charged,Both,and_left_comm,and_comm,and_assoc]
  have sub : S.filter (Charged Q a b) = (active Q).filter (Charged Q a b) := by
    ext x
    simp only [mem_filter,S,mem_sdiff,mem_insert,mem_singleton]
    exact ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,not_or.mpr
      ⟨t.2.1.ne.symm,t.2.2.1.ne.symm⟩⟩,t.2⟩⟩
  have up : ∑ x ∈ S, (score Q x + if Charged Q a b x then 2 else 0) ≤ ∑ _x ∈ S, 24 := by
    apply sum_le_sum
    intro x hx
    simp only [S,mem_sdiff,mem_insert,mem_singleton,not_or] at hx
    have bound := (h.light (h.rest x hx.1 hx.2.1 hx.2.2)).bound
    split
    next yes =>
      obtain ⟨av,bv,no,y,by',xy⟩ := yes
      have := h.low av bv no xy by'
      omega
    next => omega
  rw [sum_add_distrib,← sum_filter,sub,sum_const,smul_eq_mul,sum_const,smul_eq_mul] at up
  rw [flip] at cb
  obtain ⟨r,d,t⟩ := h.totals
  unfold S at up
  omega

end Hubs
end Erdos151.Order67.G11Core.Excess
