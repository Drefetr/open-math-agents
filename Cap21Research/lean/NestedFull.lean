import NestedContact

/-! A vertex with 21 bare neighbours can meet every initial active
vertex directly or by a path whose final edge is bare. -/
namespace Erdos151.Cap21.Nested
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

variable {n : ℕ} {G : SimpleGraph (Fin n)}

def full (G : SimpleGraph (Fin n)) :=
  (activeSet G)ᶜ.filter (fun y => (cutRow G y).b = 21)

open private Erdos151.Cap21.Reach.short from TwentyReach

theorem room (h4 : G.CliqueFree 4) (cap : graphCap G 21) {x} (hx : x ∈ activeSet G) :
    (full G).card ≤ 21*(cutRow G x).h + 12*(cutRow G x).a := by
  let X := full G
  let I := (activeSet G)ᶜ
  let Y : Finset (Fin n) := {x}
  have sub : X ⊆ I := filter_subset ..
  have data (v) (hv : v ∈ X) : G.degree v = 21 ∧ degTo (markedGraph G) univ v = 0 := by
    have h := degTo_partition G univ v
    rw [degTo_univ,show bareInto G univ v = 21 from (mem_filter.mp hv).2] at h
    have := degree_cap h4 cap v
    omega
  have zero (z) : degTo (markedGraph G) X z = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro v h
    have ⟨hv,hz⟩ := mem_filter.mp h
    have b := (data v hv).2
    exact (ne_of_gt (card_pos.mpr ⟨z,mem_filter.mpr ⟨mem_univ z,hz.symm⟩⟩)) b
  have one (v) (hv : v ∈ X) :
      2 ≤ 2 * degTo G Y v + ∑ z ∈ Y, budget G v z := by
    have h := first_contacts h4 Y v
    have b := unhit_bound_of h4 cap v
    rw [(data v hv).1] at b
    change (addableSet G v).card < 1 at b
    have c := contact_room G Y v
    have ne : v ∉ Y := fun e => mem_compl.mp (sub hv) ((mem_singleton.mp e).symm ▸ hx)
    rw [if_neg ne,show Y.card = 1 from card_singleton x] at c
    have le : clippedTo G Y v ≤ ∑ z ∈ Y, budget G v z := by
      rw [← sum_clipped]
      exact sum_le_sum (fun _ _ => clipped_le ..)
    omega
  have total := sum_le_sum one
  rw [sum_const,smul_eq_mul,sum_add_distrib,← mul_sum,cut_symm,budget_total] at total
  simp only [zero,zero_mul,add_zero,Y,sum_singleton] at total
  have dist : degTo G X x ≤ (cutRow G x).h := by
    rw [degTo_partition,zero,add_zero,row_h]
    exact card_le_card (filter_subset_filter _ sub)
  have ub := Erdos151.Cap21.Reach.short h4 cap hx
  have up : (∑ z, 2*degTo G X z * bareInto G {x} z) ≤
      ∑ z ∈ univ.filter ((bare G).Adj x), 2*degTo G I z := by
    have t := degTo_sum (bare G) Y univ (fun z => 2*degTo G I z)
    rw [show Y = {x} from rfl,sum_singleton] at t
    rw [t]
    apply sum_le_sum
    intro z _
    rw [Nat.mul_comm]
    apply Nat.mul_le_mul_left
    exact Nat.mul_le_mul_left 2 (card_le_card (filter_subset_filter _ sub))
  have dx : degTo G I x = (cutRow G x).h + (cutRow G x).r := by
    rw [degTo_partition,row_h,row_r]; rfl
  unfold Reach.links at ub
  dsimp only [I,X] at *
  omega

#print axioms room
end
end Erdos151.Cap21.Nested
