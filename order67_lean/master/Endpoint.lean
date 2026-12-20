import order67_lean.master.Core
import order67_lean.master.EndpointPrices

/-! Apply the unweighted comparison to the low endpoint. Only supports
larger than 43 can require a new deletion estimate. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices ComparisonFloors LiveDeletion
variable {G : Host}

def Pays (G : Host) : Prop :=
  ∃ j P p a, Walk G j P p a ∧ Colourable (inherited G P) ∧
    0 ≤ 3 * (4 * (val strong13 (67-j) : Int) + p + endpointLoss G - 1336) + headroom G

/-- A necessary numerical failure, independent of any choice of links.
At a terminal walk with j deletions even the minimal payment of 16j
must be insufficient. The case j=1 never needs separate treatment. -/
def Shortfall (G : Host) : Prop :=
  ∃ j : Nat, 2 ≤ j ∧ j ≤ 12 ∧ 8*(j : Int) ≤ exc (J G) ∧
    3 * (4 * (val strong13 (67-j) : Int) + 16*(j : Int) + endpointLoss G - 1336) +
      headroom G < 0

structure EndpointInputs : Prop where
  contacts : ∀ G, Bad G → NoSigning G → Complete G → highCount G ≤ 25 →
    ∀ r (L : Links G r), Retained L → Contacts L
  trim : ∀ G, Bad G → NoSigning G → Complete G → highCount G ≤ 25 →
    full G ≤ 102 → ∀ r (L : Links G r), Retained L → Contacts L → Trimming G r 12
  large : ∀ G, Bad G → NoSigning G → Complete G → highCount G ≤ 23 →
    44 ≤ supportSize G → full G ≤ 102 → 16 ≤ exc (J G) → exc (J G) ≤ 102 →
    Shortfall G → Pays G

theorem shortfall (b : Bad G) (tests : LowerDensity.LocalTests G)
    (hi : highCount G ≤ 23) (large : 44 ≤ supportSize G) (top : exc (J G) ≤ 102)
    (miss : ¬ Pays G) : Shortfall G := by
  obtain ⟨j,P,p,a,w,c⟩ := stop_exists b.free b.cap tests .root
  obtain ⟨_,e,lo,_,_⟩ := accounting b.free b.cap tests w
  have := energy_nonneg b.free P
  have cash : 3 * (4 * (val strong13 (67-j) : Int) + 16*(j : Int) + endpointLoss G - 1336) +
      headroom G < 0 :=
    Int.lt_of_not_ge fun h => miss ⟨j,P,p,a,w,c,by omega⟩
  refine ⟨j,?_,by omega,by omega,cash⟩
  have := internal_le_debt b.free b.cap
  have start : ¬ Colourable (inherited G (fun _ => True)) :=
    fun h => b.bad (h.mono (fun _ _ e => ⟨e,trivial,trivial⟩))
  have high := energy_min b.free b.cap tests start
  rw [energy,WitnessCore.live_all] at high
  change 8 ≤ exc (J G) at high
  have cases : j = 0 ∨ j = 1 ∨ 2 ≤ j := by omega
  unfold endpointLoss headroom at cash
  rcases cases with rfl|rfl|h
  · rw [show val strong13 (67-0) = 338 by decide] at cash
    omega
  · rw [show val strong13 (67-1) = 324 by decide] at cash
    omega
  exact h

theorem endpoint_walk (a : Local) (rows : EndpointInputs) (b : Bad G)
    (stop : NoSigning G) (done : Complete G) (hi : highCount G ≤ 25)
    (fullHi : full G ≤ 102) (top : exc (J G) ≤ 102) : Pays G := by
  by_cases small : supportSize G ≤ 43
  · have fl := order27_of_support b.free b.cap (a.density.localTests b.free) small
      (Review.data a.early b.free b.cap)
    have f := facts a b fl
    obtain ⟨j,P,p,t,w,c,_,_,paid⟩ := paid_walk b.free b.cap b.bad small fl f.individual top
      (cutoff := 57) (.inl (by decide))
    refine ⟨j,P,p,t,w,c,?_⟩
    rw [show endpointLoss G = allowanceLoss G 57 from rfl]
    unfold headroom
    omega
  apply Classical.byContradiction
  intro miss
  have := support_bound b.free b.cap
  have lack := shortfall b (a.density.localTests b.free) (by omega) (by omega) top miss
  have low : 16 ≤ exc (J G) := by obtain ⟨_,_,_,_,_⟩ := lack; omega
  exact miss (rows.large G b stop done (by omega) (by omega) fullHi low top lack)

/-- The endpoint proof no longer assumes a contradiction at every H ≤ 25.
Only the large-support branch can still need a deletion payment. -/
theorem endpoint (a : Local) (l : Lower) (rows : EndpointInputs) : ReducedEndpoint := by
  intro G b stop done hi
  obtain ⟨r,L,ret,sat⟩ := completedLinks b.free
  have c := rows.contacts G b stop done hi r L ⟨ret,sat⟩
  have inputs := c.inputs b.free b.cap ret
  have limit := endpoint_full b.free b.cap hi L inputs
  have top : exc (J G) ≤ 102 := by
    have := crossing_identity b.free
    have := crossing_nonneg G
    omega
  obtain ⟨j,P,p,t,w,col,paid⟩ := endpoint_walk a rows b stop done hi limit top
  have tests := a.density.localTests b.free
  have e := (accounting b.free b.cap tests w).2.1
  have := energy_nonneg b.free P
  have trim := rows.trim G b stop done hi limit r L ⟨ret,sat⟩ c
  have := terminal_floor b.free b.cap tests l.nine l.ten trim w col (by omega)
  have := endpoint_strict b.free b.cap hi L inputs
  omega

end Erdos151.Order67.Master
