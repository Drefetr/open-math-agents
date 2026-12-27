import TenLights

/-! Four ten-neighbours at each eight, but at most three eights at
    each ten. Combine with the earlier incidence estimate, which
    includes the demand from degree-nine vertices. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {R : SimpleGraph (Fin 67)}

theorem light_capacity (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (small : R.edgeFinset.card ≤ 93) :
    4*(lights R (sites R)).card ≤ 3*(large R (sites R)).card := by
  let L := lights R (sites R)
  let T := large R (sites R)
  have ok := responds67 k m (fun i hi => (top i hi).trans (by decide))
  have thin : Thin R := by unfold Thin; omega
  have need (i) (hi : i ∈ L) : 4 ≤ into R T i := by
    have eight : R.degree i = 8 := (mem_filter.mp hi).2
    have b := four_tens k m eight top (eight_survives k m thin eight (ok i))
    rw [valence]
    apply Int.ofNat_le.mpr
    refine b.trans (card_le_card ?_)
    intro j hj
    obtain ⟨mem,high⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨neighbors_in R i mem,high⟩,(mem_neighborFinset ..).mp mem⟩
  have cap (i) (hi : i ∈ T) : into R L i ≤ 3 := by
    obtain ⟨mem,high⟩ := mem_filter.mp hi
    have b := ten_three_lights k m (ok i) (le_antisymm (top i mem) high) small
    rw [valence]
    apply Int.ofNat_le.mpr
    refine le_trans (card_le_card ?_) b
    intro j hj
    obtain ⟨pos,adj⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨(mem_neighborFinset ..).mpr adj,(mem_filter.mp pos).2⟩
  have b := (sum_le_sum need).trans ((cross_comm R L T).trans_le (sum_le_sum cap))
  rw [sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul] at b
  change 4*L.card ≤ 3*T.card
  omega

theorem light_excess (k : R.CliqueFree 4) (m : Minimal R)
    (top : ∀ i ∈ sites R, R.degree i ≤ 10) (lo : 20 ≤ order R)
    (small : R.edgeFinset.card ≤ 93) : 22 ≤ exc R := by
  have cap := light_capacity k m top small
  have bal := weight_balance (Subset.refl (sites R)) k m top
  rw [sites_card] at bal
  have mass : (load R (sites R):ℤ) = exc R := by
    have := total_load k m
    rw [exc,Relabel.mass_size]
    omega
  have few : (allTens R).card ≤ (large R (sites R)).card :=
    card_le_card fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1, (mem_filter.mp h).2.ge⟩
  have := incidence_eighty k m top lo (by omega)
  omega

variable {n C : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {z : Fin n} {m : ℤ}

/-- Every witness through a live vertex fits in the live set. At
    order twenty, even twenty-one units of excess would cost at most
    ninety edges. This is inside the ninety-three edge range. -/
theorem twenty_excess (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m)
    (size : (liveSet G T).card ≤ 20) : 22 ≤ energy G T := by
  obtain ⟨Q,w,sub,_⟩ := hz
  have inc := supported w sub
  have lo := (intrinsic20 h4 w).1
  have hi := (card_le_card inc).trans size
  rw [sites_card] at hi
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t:=67) Q (by omega) (by omega)
  have top : ∀ i ∈ sites R, R.degree i ≤ 10 := by
    apply copy_top l
    intro i hi
    have := (degree_le w sub i).trans (peak.top (inc hi))
    omega
  have lift := energy_contains h4 w sub
  rw [l.exc_eq] at lift
  rw [l.order_eq] at lo hi
  by_contra! low
  have small : R.edgeFinset.card ≤ 93 := by
    rw [exc,Relabel.mass_size] at lift
    omega
  have := light_excess (from_four (l.free (h4.anti (fun _ _ h => (w.1 h).1))))
    (l.minimal w.2) top lo small
  omega

theorem excess_cut (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m) :
    22 ≤ energy G T + 2*((liveSet G T).card - 20:ℤ) := by
  have lo : 20 ≤ (liveSet G T).card := by
    obtain ⟨Q,w,sub,_⟩ := hz
    have pos := (intrinsic20 h4 w).1
    rw [← sites_card] at pos
    exact pos.trans (card_le_card (supported w sub))
  have first := twenty_excess h4 hz peak
  have other := density h4 hz peak
  omega

#print axioms light_capacity
#print axioms light_excess
#print axioms twenty_excess
#print axioms excess_cut
end
end Erdos151.Adaptive.Intrinsic
