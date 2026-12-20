import order67_lean.master.Core
import order67_lean.master.LargePrice

/-! The low endpoint uses the same contact hypotheses as the next
six counts. On large supports a single price pays for every walk. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices ComparisonFloors LiveDeletion
variable {G : Host}

def Pays (G : Host) : Prop :=
  ∃ j P p a, Walk G j P p a ∧ Colourable (inherited G P) ∧
    1336 ≤ 4 * (val strong13 (67-j) : Int) + p + endpointLoss G

/-- The strong comparison floor loses at most fourteen per deletion.
At 44 or more active vertices the price 4e−D ≤ 21 compensates for
this loss using only the minimum payment and the energy drop. -/
theorem large_walk (b : Bad G) (tests : LowerDensity.LocalTests G)
    (large : 44 ≤ supportSize G) (top : exc (J G) ≤ 102)
    (price : 4 * exc (J G) - debt G ≤ 21) : Pays G := by
  obtain ⟨j,P,p,a,w,c⟩ := stop_exists b.free b.cap tests .root
  obtain ⟨_,e,lo,_,_⟩ := accounting b.free b.cap tests w
  have := energy_nonneg b.free P
  have scan : (List.range 13).all (fun i =>
      decide (338 ≤ val strong13 (67-i) + 14*i)) = true := by decide +kernel
  have := of_decide_eq_true (List.all_eq_true.mp scan j (List.mem_range.mpr (by omega)))
  refine ⟨j,P,p,a,w,c,?_⟩
  unfold endpointLoss
  omega

theorem endpoint_walk (a : Local) (b : Bad G) (hi : highCount G ≤ 25)
    {r : V → Nat} (L : Links G r) (source : LowerPrices.Inputs L) : Pays G := by
  have tests := a.density.localTests b.free
  have top : exc (J G) ≤ 102 := by
    have := endpoint_full b.free b.cap hi L source
    have := crossing_identity b.free
    have := crossing_nonneg G
    omega
  by_cases small : supportSize G ≤ 43
  · have fl := order27_of_support b.free b.cap tests small (Review.data a.early b.free b.cap)
    have f := facts a b fl
    obtain ⟨j,P,p,t,w,c,_,_,paid⟩ := paid_walk b.free b.cap b.bad small fl f.individual top
      (cutoff := 57) (.inl (by decide))
    exact ⟨j,P,p,t,w,c,paid⟩
  have := support_bound b.free b.cap
  exact large_walk b tests (by omega) top (large_price b.free b.cap (by omega) (by omega) L source)

/-- No separate endpoint or deletion assumption enters here. -/
theorem endpoint (a : Local) (l : Lower 0) : ReducedEndpoint := by
  intro G b stop done hi
  obtain ⟨r,L,ret,sat⟩ := completedLinks b.free
  have c := l.contacts G b stop done (Nat.zero_le _) (by omega) r L ⟨ret,sat⟩
  have source := contact_inputs a b stop ⟨ret,sat⟩ c
  obtain ⟨j,P,p,t,w,col,paid⟩ := endpoint_walk a b hi L source
  have := terminal_floor b.free b.cap (a.density.localTests b.free) l.nine l.ten
    (trimming stop ret b.free j) w col (Nat.le_refl _)
  have := endpoint_price b.free b.cap hi L source
  omega

end Erdos151.Order67.Master
