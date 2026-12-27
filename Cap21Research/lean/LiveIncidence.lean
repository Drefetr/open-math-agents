import TenIncidence

/-! At most 23 live vertices suffice for the small-witness incidence
    floor. Above 105 edges, parity and the degree histogram suffice. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {z : Fin n} {m b : ℤ}

def WitnessFloor (b : ℤ) : Prop :=
  ∀ {R : SimpleGraph (Fin 67)}, R.CliqueFree 4 → Minimal R →
    (∀ i ∈ sites R, R.degree i ≤ 10) → 20 ≤ order R → R.edgeFinset.card ≤ 105 →
    b ≤ exc R + 12*(allTens R).card

theorem small_incidence (bound : WitnessFloor b) (cap : b ≤ 82)
    (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m)
    (size : (liveSet G T).card ≤ 23) : b ≤ energy G T + 12*(liveTens G T).card := by
  obtain ⟨Q,w,sub,_⟩ := hz
  have inc := supported w sub
  have lo := (intrinsic20 h4 w).1
  have hi := card_le_card inc
  rw [sites_card] at hi
  have lift := energy_contains h4 w sub
  by_cases small : Q.edgeFinset.card ≤ 105
  · obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t:=67) Q (by omega) (by omega)
    have top : ∀ i ∈ sites R, R.degree i ≤ 10 := by
      apply copy_top l
      intro i hi
      have := (degree_le w sub i).trans (peak.top (inc hi))
      omega
    have edges : R.edgeFinset.card ≤ 105 := by
      have eq := l.exc_eq
      rw [exc,exc,Relabel.mass_size,Relabel.mass_size,l.order_eq] at eq
      omega
    have down : (allTens R).card ≤ (liveTens G T).card := by
      refine card_le_card_of_injOn l.b ?_ ?_
      · intro i hi
        obtain ⟨mem,d⟩ := mem_filter.mp hi
        obtain ⟨j,a⟩ := mem_sites.mp mem
        have live := inc (member (l.down a))
        have eq := l.degrees (l.down a)
        rw [l.right a,degree_eq,degree_eq] at eq
        have le := degree_le w sub (l.b i)
        have := peak.top live
        exact mem_filter.mpr ⟨live,by unfold extraAt; omega⟩
      · intro i hi j hj eq
        obtain ⟨_,a⟩ := mem_sites.mp (mem_filter.mp hi).1
        obtain ⟨_,b⟩ := mem_sites.mp (mem_filter.mp hj).1
        exact (l.right a).symm.trans ((congrArg l.f eq).trans (l.right b))
    rw [l.order_eq] at lo
    rw [l.exc_eq] at lift
    have := bound (from_four (l.free (h4.anti (fun _ _ h => (w.1 h).1))))
      (l.minimal w.2) top lo edges
    omega
  · rw [exc,Relabel.mass_size] at lift
    have := histogram h4 peak
    omega

theorem incidence_floor (bound : WitnessFloor b) (cap : b ≤ 82)
    (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m) :
    b ≤ energy G T + 12*(liveTens G T).card + 16*((liveSet G T).card - 20:ℤ) := by
  have lo : 20 ≤ (liveSet G T).card := by
    obtain ⟨Q,w,sub,_⟩ := hz
    have pos := (intrinsic20 h4 w).1
    rw [← sites_card] at pos
    exact pos.trans (card_le_card (supported w sub))
  have earlier := density h4 hz peak
  have few := small_incidence bound cap h4 hz peak
  omega

theorem incidence_cut (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m) :
    80 ≤ energy G T + 12*(liveTens G T).card + 16*((liveSet G T).card - 20:ℤ) :=
  incidence_floor (fun {_} => incidence_eighty) (by decide) h4 hz peak

#print axioms small_incidence
#print axioms incidence_floor
#print axioms incidence_cut
end
end Erdos151.Adaptive.Intrinsic
