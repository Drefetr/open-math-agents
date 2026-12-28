import DownFit174

/-! Charge the vertices that cannot reach all inactive vertices by
direct contacts and paths whose first step is bare. Choose them
simultaneously and bound the remaining two-step paths once. -/
namespace Erdos151.Cap21.Down
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Order67 Erdos151.Order67.G12
open scoped Classical
noncomputable section

open Reach (links)
open private Erdos151.Cap21.Reach.short from TwentyReach
variable {n : ℕ} {G : SimpleGraph (Fin n)} {Y : Finset (Fin n)}
private theorem demand (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (inc : Y ⊆ activeSet G) {v : Fin n} (hv : v ∈ (activeSet G)ᶜ) :
    2*Y.card ≤ 2*degTo G Y v + (∑ x ∈ Y, budget G v x) + 2*holes (G.degree v) + 2*(supportSize G-30) := by
  have h := first_contacts h4 Y v
  have b := unhit_bound_of h4 cap v
  have room := contact_room G Y v
  rw [if_neg (fun e => mem_compl.mp hv (inc e))] at room
  have le : clippedTo G Y v ≤ ∑ x ∈ Y, budget G v x := by
    rw [← sum_clipped]
    exact sum_le_sum (fun _ _ => clipped_le ..)
  have sz : Y.card ≤ supportSize G := card_le_card inc
  unfold holes
  omega

theorem contacts (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    (inc : Y ⊆ activeSet G) :
    2*Y.card*(n-supportSize G) ≤ (∑ z, supply (cutRow G z)) + (∑ x ∈ Y, links (cutRow G x)) + (n-supportSize G)*(2*(supportSize G-30)) := by
  let I := (activeSet G)ᶜ
  have low := sum_le_sum (s:=I) (fun y hy => demand h4 cap inc hy)
  have up := sum_le_sum (s:=Y) (fun x hx => Erdos151.Cap21.Reach.short h4 cap (inc hx))
  have flow : (∑ z, degTo (markedGraph G) I z * degTo (markedGraph G) Y z) ≤
      ∑ z, (cutRow G z).r * (cutRow G z).q := by
    apply sum_le_sum
    intro z _
    rw [row_r]
    exact Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ inc))
  have eq : (∑ z, supply (cutRow G z)) =
      (∑ z, (cutRow G z).r * (cutRow G z).q) + ∑ y ∈ I, 2*holes (G.degree y) := by
    unfold supply
    rw [sum_add_distrib]
    congr 1
    simp only [row_degree,show ∀ y, (cutRow G y).live = true ↔ active G y from fun _ => decide_eq_true_iff]
    rw [sum_ite]
    simp [show univ.filter (fun x => ¬ active G x) = I by ext; simp [I]]
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum,cut_symm,
    budget_total,sum_add_distrib] at low
  rw [sum_add_distrib,← mul_sum,degTo_sum] at up
  have c : I.card = n - supportSize G := by rw [show I = (activeSet G)ᶜ from rfl, card_compl, Fintype.card_fin]; rfl
  rw [sum_const,smul_eq_mul,c,mul_comm _ (2*Y.card)] at low
  have bareEq : (∑ z, 2*degTo G I z * bareInto G Y z) =
      ∑ z, degTo (bare G) Y z * (2*degTo G I z) :=
    sum_congr rfl fun _ _ => Nat.mul_comm _ _
  rw [bareEq] at low
  rw [eq]
  dsimp only [I] at *
  omega


theorem deficit_bound {G : SimpleGraph (Fin 174)} (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    -(348 * ((supportSize G - 30 : ℕ) : ℤ)) ≤ ∑ z, gain (cutRow G z) := by
  let A := activeSet G
  let Y := A.filter (fun x => links (cutRow G x) < 288)
  have sub : Y ⊆ activeSet G := filter_subset ..
  have sz : Y.card ≤ supportSize G := card_le_card sub
  have sn : supportSize G ≤ 174 := by
    change (activeSet G).card ≤ 174
    simpa only [Fintype.card_fin] using card_le_univ (activeSet G)
  have low := contacts h4 cap sub
  have bound : 288*Y.card ≤ (∑ z, supply (cutRow G z)) + (∑ x ∈ Y, links (cutRow G x)) +
      348 * (supportSize G - 30) := by
    have h := Nat.mul_le_mul_left (2*Y.card)
      (show 144 ≤ 174 - supportSize G + (supportSize G - 30) by omega)
    have p := Nat.mul_le_mul_right (2*(supportSize G - 30))
      (show 174 - supportSize G + Y.card ≤ 174 by omega)
    nlinarith only [h,p,low]
  have eq : (∑ z, gain (cutRow G z)) = (∑ z, (supply (cutRow G z) : ℤ)) -
      (∑ z ∈ Y, (288-(links (cutRow G z) : ℤ))) := by
    rw [← univ_inter Y,← sum_ite_mem]
    unfold gain
    rw [sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro z _
    simp only [Y,A,mem_filter,row_live179,root_live]
    by_cases hz : z ∈ activeSet G
    · simp only [hz,if_true,true_and]
      split <;> omega
    · simp [hz]
  rw [eq,sum_sub_distrib,sum_const,nsmul_eq_mul,← Nat.cast_sum,← Nat.cast_sum]
  omega

#print axioms contacts
#print axioms deficit_bound

end
end Erdos151.Cap21.Down
