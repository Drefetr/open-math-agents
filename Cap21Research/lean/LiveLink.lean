import FourTenLink
import LiveClients

/-! A single linear inequality at low peaks. Only the proof on the
    smallest live sets needs the restriction on links of four tens. -/
namespace Erdos151.Adaptive.Intrinsic
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section

variable {n C : ℕ} {G : SimpleGraph (Fin n)} {T : Finset (Fin n)} {z : Fin n} {m : ℤ}

theorem small_link (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m)
    (size : (liveSet G T).card ≤ 21) (zero : extraAt G T z = 0) :
    (eights G T z).card + 8 ≤ 2*(liveTens G T).card := by
  obtain ⟨Q,w,sub,y,e⟩ := hz
  obtain ⟨R,a,k,m,top,thin,edges,eight,up,down⟩ :=
    witness_transfer h4 w sub e peak zero (small_edges w sub peak size)
  have := link_bound k m top thin edges eight
  omega

theorem link_cut (h4 : G.CliqueFree 4) (hz : Live G T z) (peak : LowPeak C G T m) :
    (eights G T z).card + (8:ℤ) ≤
      2*(liveTens G T).card + 3*((liveSet G T).card - 20:ℤ) + 8*extraAt G T z := by
  have lo : 20 ≤ (liveSet G T).card := by
    obtain ⟨Q,w,sub,_⟩ := hz
    have base := (intrinsic20 h4 w).1
    rw [← Order27.sites_card] at base
    exact base.trans (card_le_card (supported w sub))
  have mem : z ∈ liveSet G T := mem_filter.mpr ⟨hz.mem,hz⟩
  have nn := live_weight_nonneg h4 mem
  change 0 ≤ extraAt G T z at nn
  have sub : eights G T z ⊆ liveEights G T :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have inc := card_le_card sub
  have hist := histogram h4 peak
  have floor := (density h4 hz peak).1
  have count : ((eights G T z).card:ℤ) + (tens G T z).card ≤ 8 + extraAt G T z := by
    have dis : Disjoint (eights G T z) (tens G T z) := by
      refine disjoint_left.mpr fun x a b => ?_
      have := (mem_filter.mp a).2.2
      have := (mem_filter.mp b).2.2
      omega
    have bound : eights G T z ∪ tens G T z ⊆ (liveSet G T).filter ((markedGraph G).Adj z) := by
      intro x hx
      rcases mem_union.mp hx with h|h <;>
        exact mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.1⟩
    have := card_le_card bound
    rw [card_union_of_disjoint dis] at this
    rw [extraAt,into_card]
    omega
  have ten : tens G T z ⊆ liveTens G T :=
    fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,(mem_filter.mp h).2.2⟩
  have := card_le_card ten
  by_cases zero : extraAt G T z = 0
  · have localBound := fun size => small_link h4 hz peak size zero
    have contacts := fun size => four h4 hz peak size zero
    omega
  · omega

#print axioms small_link
#print axioms link_cut
end
end Erdos151.Adaptive.Intrinsic
