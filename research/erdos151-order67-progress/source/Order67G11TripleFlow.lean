import Order67G11RepairReverse

/-! Count the payment made by the repair vertices, reversing the two
endpoints of each outsider pair. -/
namespace Erdos151.Order67.G11.Triple
open Finset SimpleGraph G12 Generalisation12.Luna
open scoped Classical

variable (G : SimpleGraph (Fin 67))

noncomputable def outgoing (v : Fin 67) : Nat :=
  if bareDegree G v < 6 then ∑ x ∈ coverOutsiders G v, Repair.reverseCharge G v x else 0

noncomputable def incoming (x : Fin 67) : Nat :=
  if 5 ≤ G.degree x - bareDegree G x then
    ∑ v ∈ (coverOutsiders G x).filter (fun v => bareDegree G v < 6),
      (2*contactB G x v + contactU G x v - 4)
  else 0

theorem exchange : ∑ v, outgoing G v = ∑ x, incoming G x := by
  let z v x := if x ∈ coverOutsiders G v then
    (if bareDegree G v < 6 then Repair.reverseCharge G v x else 0) else 0
  have a (v) : outgoing G v = ∑ x, z v x := by
    by_cases hv : bareDegree G v < 6
    · simp only [z,outgoing,hv,if_true,← sum_filter]
      simp
    simp [z,outgoing,hv]
  have b (x) : incoming G x = ∑ v, z v x := by
    have e (v) : x ∈ coverOutsiders G v ↔ v ∈ coverOutsiders G x := by
      simp only [cover_outsiders_eq_outsiderSet,outsiderSet,mem_filter,mem_univ,true_and]
      exact ⟨fun h => ⟨Ne.symm h.1,fun a => h.2 a.symm⟩,
        fun h => ⟨Ne.symm h.1,fun a => h.2 a.symm⟩⟩
    by_cases hx : 5 ≤ G.degree x - bareDegree G x
    · simp only [z,incoming,hx,if_true,Repair.reverseCharge,e,← sum_filter]
      simp
    simp [z,incoming,hx,Repair.reverseCharge]
  simp_rw [a,b]
  exact sum_comm

theorem exchange_cost (rho : Nat) :
    ∑ v, Int.ofNat (rho * outgoing G v) = ∑ x, Int.ofNat (rho * incoming G x) := by
  simp only [Int.ofNat_eq_natCast,← Nat.cast_sum,← mul_sum,exchange]

#print axioms exchange_cost
end Erdos151.Order67.G11.Triple
