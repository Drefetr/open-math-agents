import EightPair
import LiveIncidence

/-! Each internal edge in the tens costs two incidences. If there are
    no eights, the degree sum already forces a larger excess. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

private theorem pair_mass {n : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)}
    {i j} (hi : i ∈ T) (hj : j ∈ T) (edge : G.Adj i j) : 2 ≤ mass G T := by
  change 2 ≤ cutMass G T T
  rw [cutMass_card]
  have two : 1 < (((T ×ˢ T).filter fun p => G.Adj p.1 p.2).card) := by
    rw [one_lt_card]
    simp only [mem_filter,mem_product]
    exact ⟨(i,j),⟨⟨hi,hj⟩,edge⟩,(j,i),⟨⟨hj,hi⟩,edge.symm⟩,
      fun e => edge.ne (Prod.mk.inj e).1⟩
  omega

theorem incidence_eighty_two : WitnessFloor 82 := by
  intro R k m top lo small
  have thin : Thin R := by unfold Thin; omega
  have b := incidence k m top thin small
  by_cases light : ∃ a ∈ sites R, R.degree a = 8
  · obtain ⟨a,_,eight⟩ := light
    obtain ⟨i,hi,j,hj,edge⟩ := eight_pair k m eight top thin
    have two := pair_mass hi hj edge
    omega
  · have eq (i) (hi : i ∈ sites R) :
        wt R i = 1 + (if R.degree i = 10 then 1 else 0) := by
      have := minimum k m hi
      have := top i hi
      have ne : R.degree i ≠ 8 := fun h => light ⟨i,hi,h⟩
      unfold wt
      split <;> omega
    have sum : load R (sites R) = order R + (allTens R).card := by
      rw [load,sum_congr rfl eq,sum_add_distrib]
      simp only [allTens,sum_const,smul_eq_mul,mul_one,sites_card,sum_boole,Nat.cast_id]
    have h := total_load k m
    have bal : exc R = (order R:ℤ) + (allTens R).card := by
      rw [exc,Relabel.mass_size]
      omega
    have nn : 0 ≤ mass R (allTens R) := sum_nonneg fun _ _ => into_nonneg ..
    have five : 5 ≤ (allTens R).card := by omega
    omega

variable {n C : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {z : Fin n} {m : ℤ}

theorem sharp_small (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m)
    (size : (liveSet G T).card ≤ 23) : 82 ≤ energy G T + 12*(liveTens G T).card :=
  small_incidence incidence_eighty_two le_rfl h4 hz peak size

theorem sharp_incidence_cut (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m) :
    82 ≤ energy G T + 12*(liveTens G T).card + 16*((liveSet G T).card - 20:ℤ) :=
  incidence_floor incidence_eighty_two le_rfl h4 hz peak

#print axioms incidence_eighty_two
#print axioms sharp_small
#print axioms sharp_incidence_cut
end
end Erdos151.Adaptive.Intrinsic
