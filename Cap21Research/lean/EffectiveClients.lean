import LiveTens
import WitnessOrder.ClientFive

/-! Count effective incidences only at the degree-eight neighbours of a
    fixed eight. Each source of the centre has at most one such client. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {R : SimpleGraph (Fin 67)} {a : Fin 67}

def allTens (R : SimpleGraph (Fin 67)) := (sites R).filter fun y => R.degree y = 10

theorem client_bound (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (thin : Thin R)
    (small : R.edgeFinset.card ≤ 107) (da : R.degree a = 8) :
    (lights R (R.neighborFinset a)).card + 3 ≤ (allTens R).card := by
  let L := lights R (R.neighborFinset a)
  let S x := sources R (R.neighborFinset x)
  let T := allTens R
  have ok := responds67 k m (fun i hi => (top i hi).trans (by decide))
  have sub (x) : S x ⊆ T := by
    intro y hy
    have mem := neighbors_in R x (source_inside R _ hy)
    exact mem_filter.mpr ⟨mem,le_antisymm (top y mem) (mem_filter.mp hy).2.1⟩
  have demand (x) (hx : R.degree x = 8) : 4 ≤ (S x).card :=
    four_sources k m hx (fun y hy => le_of_eq (mem_filter.mp (sub x hy)).2)
      (eight_survives k m thin hx (ok x))
  let f (x y) : ℕ := if y ∈ S x then 1 else 0
  let load y := ∑ x ∈ L, f x y
  have need : L.card * 4 ≤ ∑ y ∈ T, load y := by
    unfold load
    rw [sum_comm,← smul_eq_mul,← sum_const]
    apply sum_le_sum
    intro x hx
    simp only [f,sum_boole,Nat.cast_id,filter_mem_eq_inter,inter_eq_right.mpr (sub x)]
    exact demand _ (mem_filter.mp hx).2
  have cap (y) (hy : y ∈ T) : load y ≤ 4 := by
    have b := ten_four_clients k m (ok y) (mem_filter.mp hy).2 small
    simp only [load,f,sum_boole,Nat.cast_id]
    refine le_trans (card_le_card ?_) b
    intro x hx
    obtain ⟨mem,src⟩ := mem_filter.mp hx
    exact ((charge_iff R x y).mp ⟨(mem_filter.mp mem).2,src⟩).2
  have tight (y) (hy : y ∈ S a) : load y ≤ 1 := by
    have edge : degIn R L y + 9 ≤ R.degree y := (mem_filter.mp hy).2.2
    have ten : R.degree y = 10 := (mem_filter.mp (sub a hy)).2
    simp only [load,f,sum_boole,Nat.cast_id]
    refine le_trans (b := degIn R L y) (card_le_card ?_) (by omega)
    intro x hx
    obtain ⟨mem,src⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨mem,((mem_neighborFinset _ _ _).mp (source_inside R _ src)).symm⟩
  have full := sum_le_sum (s := T \ S a) (fun y hy => cap y (mem_sdiff.mp hy).1)
  have part := sum_le_sum tight
  rw [sum_const,smul_eq_mul] at full part
  rw [← sum_sdiff (sub a)] at need
  have := card_sdiff_add_card_eq_card (sub a)
  have := demand a da
  change L.card + 3 ≤ T.card
  omega

#print axioms client_bound
end
end Erdos151.Adaptive.Intrinsic
