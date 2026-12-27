import LiveDensity
import WitnessOrder.FourTens

/-! Choose a minimal witness through the last vertex. Transfer its
    degree-ten neighbours injectively back into the actual live graph. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {z : Fin n} {m : ℤ}

def tens (G : SimpleGraph (Fin n)) (T : Finset (Fin n)) (z : Fin n) :=
  (liveSet G T).filter fun y => (markedGraph G).Adj z y ∧ extraAt G T y = 2

theorem four (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m)
    (size : (liveSet G T).card ≤ 23) (zero : extraAt G T z = 0) :
    4 ≤ (tens G T z).card := by
  obtain ⟨Q,w,sub,y,e⟩ := hz
  have inc := supported w sub
  have small : order Q ≤ 23 := by rw [← sites_card]; exact (card_le_card inc).trans size
  have lo := (intrinsic20 h4 w).1
  obtain ⟨R,⟨l⟩⟩ := Relabel.exists_copy (t:=67) Q (by omega) (by omega)
  have k := from_four (l.free (h4.anti (fun _ _ h => (w.1 h).1)))
  have minimal := l.minimal w.2
  have top : ∀ i ∈ sites R, R.degree i ≤ 10 := by
    apply copy_top l
    intro i hi
    have := (degree_le w sub i).trans (peak.top (inc hi))
    omega
  have thin : Thin R := by
    have bound := sum_le_sum top
    rw [sum_sites,sum_const,smul_eq_mul,sites_card] at bound
    rw [l.order_eq] at small
    unfold Thin
    omega
  have eight : R.degree (l.f z) = 8 := by
    have eq := l.degrees e
    have le := degree_le w sub z
    have low := witnessDegree h4 w e
    rw [degree_eq,degree_eq] at eq
    rw [degree_eq] at low
    unfold extraAt at zero
    omega
  have response := responds67 k minimal (fun i hi => (top i hi).trans (by decide)) (l.f z)
  have many := four_tens k minimal eight top (eight_survives k minimal thin eight response)
  refine many.trans (card_le_card_of_injOn l.b ?_ ?_)
  · intro i hi
    obtain ⟨mem,d⟩ := mem_filter.mp hi
    have adj := (mem_neighborFinset _ _ _).mp mem
    have down := l.down adj
    rw [l.left e] at down
    have live := inc (member down.symm)
    have transfer := l.degrees down.symm
    rw [l.right adj.symm,degree_eq,degree_eq] at transfer
    have le := degree_le w sub (l.b i)
    have := peak.top live
    exact mem_filter.mpr ⟨live,w.1 down,by unfold extraAt; omega⟩
  · intro i hi j hj eq
    have a := (mem_neighborFinset _ _ _).mp (mem_filter.mp hi).1
    have b := (mem_neighborFinset _ _ _).mp (mem_filter.mp hj).1
    exact (l.right a.symm).symm.trans ((congrArg l.f eq).trans (l.right b.symm))

theorem contact (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m) :
    23 ≤ ((tens G T z).card:ℤ) + ((liveSet G T).card - 1:ℤ) + 4*extraAt G T z := by
  have nn := live_weight_nonneg h4 (mem_filter.mpr ⟨hz.mem,hz⟩ : z ∈ liveSet G T)
  change 0 ≤ extraAt G T z at nn
  have step := four h4 hz peak
  obtain ⟨Q,w,sub,_⟩ := hz
  have lo := (intrinsic20 h4 w).1
  rw [← sites_card] at lo
  have := card_le_card (supported w sub)
  omega

#print axioms four
#print axioms contact
end
end Erdos151.Adaptive.Intrinsic
