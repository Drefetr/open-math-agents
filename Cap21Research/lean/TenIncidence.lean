import NineTens
import LiveClients

/-! Count incidences into the tens in a minimal witness. Each internal
    edge of the tens uses two units of their total degree capacity. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {R : SimpleGraph (Fin 67)}

theorem incidence (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (thin : Thin R)
    (small : R.edgeFinset.card ≤ 105) :
    4*(order R:ℤ) + mass R (allTens R) ≤ exc R + 12*(allTens R).card := by
  let T := allTens R
  have ok := responds67 k m (fun i hi => (top i hi).trans (by decide))
  have edges (i) : (large R (R.neighborFinset i)).card ≤ degIn R T i := by
    apply card_le_card
    intro j hj
    obtain ⟨mem,lo⟩ := mem_filter.mp hj
    have h := neighbors_in R i mem
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨h,le_antisymm (top j h) lo⟩,
      (mem_neighborFinset _ _ _).mp mem⟩
  have point (i) (hi : i ∈ sites R) :
      (4:ℤ) + (if i ∈ T then into R T i else 0) ≤
        (wt R i : ℤ) + into R T i + (if i ∈ T then 2 else 0) := by
    have lo := minimum k m hi
    have cap := top i hi
    rw [valence]
    unfold wt
    by_cases a : i ∈ T
    · have ten : R.degree i = 10 := (mem_filter.mp a).2
      simp only [if_pos a]
      omega
    have ne : R.degree i ≠ 10 := fun h => a (mem_filter.mpr ⟨hi,h⟩)
    have count := edges i
    simp only [if_neg a]
    by_cases eight : R.degree i = 8
    · have := four_tens k m eight top (eight_survives k m thin eight (ok i))
      omega
    · have := nine_tens k m top (x:=i) (by omega) small ((ok i).outcomes k m)
      omega
  have total := sum_le_sum point
  have sub : T ⊆ sites R := filter_subset _ _
  have cap : cutMass R (sites R) T = (T.card:ℤ)*10 := by
    rw [cross_comm]
    have d (i) (hi : i ∈ T) : into R (sites R) i = 10 := by
      rw [valence,deg_site,show R.degree i = 10 from (mem_filter.mp hi).2]
      decide
    rw [cutMass,sum_congr rfl d,sum_const,nsmul_eq_mul]
  have bal : (load R (sites R):ℤ) = exc R := by
    have h := total_load k m
    rw [exc,Relabel.mass_size]
    omega
  simp only [sum_add_distrib,← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr sub,
    sum_const,nsmul_eq_mul,sites_card,← Nat.cast_sum] at total
  change (order R:ℤ)*4 + mass R T ≤
    (load R (sites R):ℤ) + cutMass R (sites R) T + (T.card:ℤ)*2 at total
  change 4*(order R:ℤ) + mass R T ≤ exc R + 12*T.card
  omega

theorem incidence_eighty (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (lo : 20 ≤ order R)
    (small : R.edgeFinset.card ≤ 105) :
    80 ≤ exc R + 12*(allTens R).card := by
  have thin : Thin R := by unfold Thin; omega
  have b := incidence k m top thin small
  have nn : 0 ≤ mass R (allTens R) := sum_nonneg fun _ _ => into_nonneg ..
  omega

#print axioms nine_tens
#print axioms incidence
#print axioms incidence_eighty
end
end Erdos151.Adaptive.Intrinsic
