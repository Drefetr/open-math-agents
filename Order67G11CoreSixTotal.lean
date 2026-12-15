import Order67G11CoreSixLocal

/-! With no diamond on four degree-eight vertices, the total incident
triangle count forces at least six units of degree above eight. -/
namespace Erdos151.Order67.G11Core.Six
open Finset SimpleGraph Excess
open scoped Classical

variable {n : Nat} {G Q : SimpleGraph (Fin n)}

private theorem contact_count (Q : SimpleGraph (Fin n)) (A : Finset (Fin n)) :
    (∑ x ∈ A, (contacts Q x).card) ≤ ∑ y ∈ hubs Q, Q.degree y := by
  have eq (x) : contacts Q x = (hubs Q).filter (Q.Adj x) := by
    ext y
    simp only [contacts,hubs,mem_filter,mem_neighborFinset]
    exact ⟨fun h => ⟨⟨active_of_adj h.1,h.2⟩,h.1⟩,fun h => ⟨h.2,h.1.2⟩⟩
  simp_rw [eq,card_filter]
  rw [sum_comm]
  refine sum_le_sum fun y _ => ?_
  rw [← card_filter,← card_neighborFinset_eq_degree]
  exact card_le_card fun x hx => (Q.mem_neighborFinset _ _).mpr (mem_filter.mp hx).2.symm

theorem core_excess_six (core : Critical G Q) (clean : NoDiamond Q) :
    8*(active Q).card + 6 ≤ 2*Q.edgeFinset.card := by
  let H := hubs Q
  let L := active Q \ H
  have sub : H ⊆ active Q := filter_subset _ _
  have card : L.card + H.card = (active Q).card := by
    unfold L
    rw [card_sdiff_of_subset sub]
    have := card_le_card sub
    omega
  have light (x) (hx : x ∈ L) : Q.degree x = 8 := by
    obtain ⟨ax,out⟩ := mem_sdiff.mp hx
    have := core.positive x ax
    have not : ¬ 9 ≤ Q.degree x := fun h => out (mem_filter.mpr ⟨ax,h⟩)
    omega
  have high (x) (hx : x ∈ H) : 9 ≤ Q.degree x := (mem_filter.mp hx).2
  have big := sum_le_sum high
  rw [sum_const,smul_eq_mul] at big
  have degs : L.card*8 + (∑ y ∈ H, Q.degree y) = 2*Q.edgeFinset.card := by
    have h := sum_sdiff sub (f := fun x => Q.degree x)
    rw [sum_degree_active,sum_congr (s₂ := L) rfl (g := fun _ => 8) light,sum_const,
      smul_eq_mul] at h
    exact h
  have loc (x) (hx : x ∈ L) := light_bound core clean (light x hx)
  have k := contact_count Q L
  change (∑ x ∈ L, (contacts Q x).card) ≤ ∑ y ∈ H, Q.degree y at k
  have enough := sum_le_sum (fun x hx => (loc x hx).1)
  rw [sum_const,smul_eq_mul] at enough
  have order := core.twenty_one
  by_contra! small
  have tight : (∑ _y ∈ H, 9) = ∑ y ∈ H, Q.degree y := by
    rw [sum_const,smul_eq_mul]
    omega
  have top := sum_le_sum (fun x hx =>
    heavy_bound core (((sum_eq_sum_iff_of_le high).mp tight x hx).symm))
  rw [sum_const,smul_eq_mul] at top
  have bottom := sum_le_sum (fun x hx => (loc x hx).2)
  rw [sum_add_distrib,sum_const,smul_eq_mul,← mul_sum] at bottom
  obtain ⟨r,ge,eq⟩ := score_total core
  rw [← sum_sdiff sub] at eq
  change (∑ x ∈ L, score Q x) + (∑ x ∈ H, score Q x) = 6*r at eq
  omega

#print axioms core_excess_six
end Erdos151.Order67.G11Core.Six
