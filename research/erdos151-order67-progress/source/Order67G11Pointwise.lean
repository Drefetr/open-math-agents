import Order67Generalisation12SharedRoot

/-! A local upper bound for the contact sum. A low bare neighbour can
contribute at most four other forbidden incidences. A high bare neighbour
can contribute at most s−1, and a marked neighbour at most s−2. -/

namespace Erdos151.Order67.G11
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable {n s : Nat} (G : SimpleGraph (Fin n)) (hd : ∀ y, G.degree y ≤ s) (v : Fin n)

theorem highBareContacts_le : highBareContacts G v ≤ bareDegree G v := by
  exact card_le_card (show (highSet G).filter (Bare G v) ⊆ univ.filter (Bare G v) from
    filter_subset_filter (Bare G v) (subset_univ _))

private theorem bare_contact_degree_sum :
    (∑ x ∈ outsiderSet G v, (rawBareCenters G v x).card) =
      ∑ y ∈ univ.filter (Bare G v), (bareDegree G y - 1) := by
  have h := raw_bare_exact G {v}
  rw [sum_singleton] at h
  rw [h, sum_filter]
  apply sum_congr rfl
  intro y _
  have symm : Bare G y v ↔ Bare G v y := by
    constructor <;> intro h
    · exact ⟨h.1.symm,fun ⟨z,h₁,h₂⟩ => h.2 ⟨z,h₂,h₁⟩⟩
    · exact ⟨h.1.symm,fun ⟨z,h₁,h₂⟩ => h.2 ⟨z,h₂,h₁⟩⟩
  rw [card_filter, sum_singleton, symm]
  split <;> simp

include hd in
theorem raw_bare_root_le :
    (∑ x ∈ outsiderSet G v, (rawBareCenters G v x).card) ≤
      4 * (bareDegree G v - highBareContacts G v) + (s-1) * highBareContacts G v := by
  let B := univ.filter (Bare G v)
  let H := (highSet G).filter (Bare G v)
  have sub : H ⊆ B := filter_subset_filter (Bare G v) (subset_univ _)
  have low : (∑ y ∈ B \ H, (bareDegree G y - 1)) ≤ ∑ _y ∈ B \ H, 4 := by
    apply sum_le_sum
    intro y hy
    obtain ⟨hb,hn⟩ := mem_sdiff.mp hy
    have hlt : ¬ 6 ≤ bareDegree G y := by
      intro h
      exact hn (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,h⟩,(mem_filter.mp hb).2⟩)
    omega
  have high : (∑ y ∈ H, (bareDegree G y - 1)) ≤ ∑ _y ∈ H, (s - 1) := by
    apply sum_le_sum
    intro y _
    have h := original_partition G y
    have := hd y
    omega
  rw [bare_contact_degree_sum]
  change (∑ y ∈ B, (bareDegree G y - 1)) ≤ 4 * (B.card - H.card) + (s-1) * H.card
  rw [← sum_sdiff sub]
  refine (Nat.add_le_add low high).trans_eq ?_
  simp only [sum_const,smul_eq_mul,card_sdiff_of_subset sub]
  rw [Nat.mul_comm 4, Nat.mul_comm (s-1)]

include hd in
theorem raw_contact_upper :
    (∑ x ∈ coverOutsiders G v, (2 * contactB G v x + contactU G v x)) ≤
      2 * (4 * (bareDegree G v - highBareContacts G v) +
        (s-1) * highBareContacts G v + (s-2) * (G.degree v - bareDegree G v)) := by
  rw [cover_outsiders_eq_outsiderSet]
  refine (sum_le_sum (s := outsiderSet G v) (fun x _ => raw_high_pointwise G v x)).trans ?_
  rw [← mul_sum, sum_add_distrib]
  apply Nat.mul_le_mul_left
  apply Nat.add_le_add (raw_bare_root_le G hd v)
  have hm := raw_marked_root_le G s hd v
  rw [original_partition G v,Nat.add_sub_cancel_left,Nat.mul_comm (s-2)]
  exact hm

include hd in
theorem lambda_upper :
    (∑ x ∈ coverOutsiders G v, contactLambda2 G v x) ≤
      2 * (4 * (bareDegree G v - highBareContacts G v) +
        (s-1) * highBareContacts G v + (s-2) * (G.degree v - bareDegree G v)) := by
  exact le_trans (sum_le_sum fun x _ => contactLambda2_le (G := G) v x) (raw_contact_upper G hd v)

#print axioms highBareContacts_le
#print axioms raw_bare_root_le
#print axioms raw_contact_upper
#print axioms lambda_upper
end Erdos151.Order67.G11
