import order67_lean.master.Core
import order67_lean.master.LargePrice

/-! The low endpoint uses the same contact hypotheses as the next
seven counts. On large supports a single price pays for every walk. -/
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

theorem endpoint_walk (a : Local) (b : Bad G) (hi : Reduction.highCount G ≤ 25)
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
theorem endpoint (a : Local) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) : ReducedEndpoint := by
  intro G b stop done hi
  obtain ⟨r,L,ret,sat⟩ := completedLinks b.free
  have source := contact_inputs a.density.small b.free b.cap stop done (L := L) ⟨ret,sat⟩
  obtain ⟨j,P,p,t,w,col,paid⟩ := endpoint_walk a b hi L source
  have := terminal_floor b.free b.cap (a.density.localTests b.free) nine ten
    (trimming stop ret b.free j) w col (Nat.le_refl _)
  have := endpoint_price b.free b.cap hi L source
  omega

/-- The reduced lower bound needs no later prices or geometric inputs. -/
theorem reduced33 (a : Local) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 33 ≤ Reduction.highCount G := by
  have lo := Nat.lt_of_not_ge (endpoint a nine ten G b stop done)
  exact Nat.lt_of_not_ge fun hi =>
    through32 a nine ten ⟨b,stop,done,lo,hi⟩

/-- After the local order-28 tests, the completed obstruction has at least
34 highs. No cell membership or terminal ledger assumption is used here. -/
theorem reduced34 (a : Local) (l : Lower) (late : Local28 a)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 34 ≤ Reduction.highCount G := by
  have lo := reduced33 a l.nine l.ten b stop done
  obtain ⟨⟨_,data⟩,floor,hall,hist⟩ := chartInputs a.early a.paths late.ledger.bound
    (Region14.fromTests late.census late.pairs G) b.free b.cap
  have fl : WitnessCore.OrderFloor G 28 :=
    fun _ w => order28 b.free b.cap done lo data floor hall hist w
  have f := facts a b (fun Q w => Nat.le_trans (by decide : 27 ≤ 28) (fl Q w))
  have ne : Reduction.highCount G ≠ 33 := exclude33 a l f stop done fl
  omega

/-- The same local inputs exclude 34 highs, including the one-extra-mark
case. No hypothesis on the later ledger is required. -/
theorem reduced35 (a : Local) (l : Lower) (late : Local28 a)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 35 ≤ Reduction.highCount G := by
  have lo := reduced33 a l.nine l.ten b stop done
  obtain ⟨⟨_,data⟩,floor,hall,hist⟩ := chartInputs a.early a.paths late.ledger.bound
    (Region14.fromTests late.census late.pairs G) b.free b.cap
  have fl : WitnessCore.OrderFloor G 28 :=
    fun _ w => order28 b.free b.cap done lo data floor hall hist w
  have f := facts a b (fun Q w => Nat.le_trans (by decide : 27 ≤ 28) (fl Q w))
  have ne : Reduction.highCount G ≠ 33 := exclude33 a l f stop done fl
  have ne34 : Reduction.highCount G ≠ 34 := exclude34 a l f stop done fl
  omega

/-- The three count exclusions use no terminal table assumptions. -/
theorem reduced36 (a : Local) (l : Lower) (late : Local28 a)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 36 ≤ Reduction.highCount G := by
  have lo := reduced33 a l.nine l.ten b stop done
  obtain ⟨⟨_,data⟩,floor,hall,hist⟩ := chartInputs a.early a.paths late.ledger.bound
    (Region14.fromTests late.census late.pairs G) b.free b.cap
  have fl : WitnessCore.OrderFloor G 28 :=
    fun _ w => order28 b.free b.cap done lo data floor hall hist w
  have f := facts a b (fun Q w => Nat.le_trans (by decide : 27 ≤ 28) (fl Q w))
  have ne : Reduction.highCount G ≠ 33 := exclude33 a l f stop done fl
  have ne34 : Reduction.highCount G ≠ 34 := exclude34 a l f stop done fl
  have ne35 : Reduction.highCount G ≠ 35 := exclude35 a l f stop done fl
  omega

/-- On the reduced host the four count exclusions are independent of
the remaining three terminal ledgers. -/
theorem reduced37 (a : Local) (l : Lower) (late : Local28 a)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 37 ≤ Reduction.highCount G := by
  have lo := reduced36 a l late b stop done
  obtain ⟨⟨_,data⟩,floor,hall,hist⟩ := chartInputs a.early a.paths late.ledger.bound
    (Region14.fromTests late.census late.pairs G) b.free b.cap
  have fl : WitnessCore.OrderFloor G 28 :=
    fun _ w => order28 b.free b.cap done (by omega) data floor hall hist w
  have f := facts a b (fun Q w => Nat.le_trans (by decide : 27 ≤ 28) (fl Q w))
  have ne36 : Reduction.highCount G ≠ 36 := exclude36 a l f stop done fl
  omega

/-- The reduced host now has only two candidate high counts. -/
theorem reduced38 (a : Local) (l : Lower) (late : Local28 a)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 38 ≤ Reduction.highCount G := by
  have lo := reduced37 a l late b stop done
  obtain ⟨⟨_,data⟩,floor,hall,hist⟩ := chartInputs a.early a.paths late.ledger.bound
    (Region14.fromTests late.census late.pairs G) b.free b.cap
  have fl : WitnessCore.OrderFloor G 28 :=
    fun _ w => order28 b.free b.cap done (by omega) data floor hall hist w
  have f := facts a b (fun Q w => Nat.le_trans (by decide : 27 ≤ 28) (fl Q w))
  have ne37 : Reduction.highCount G ≠ 37 := exclude37 a l f stop done fl
  omega

/-- Only the upper endpoint can remain in a reduced host. -/
theorem reduced39 (a : Local) (l : Lower) (late : Local28 a)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 39 ≤ Reduction.highCount G := by
  have lo := reduced38 a l late b stop done
  obtain ⟨⟨_,data⟩,floor,hall,hist⟩ := chartInputs a.early a.paths late.ledger.bound
    (Region14.fromTests late.census late.pairs G) b.free b.cap
  have fl : WitnessCore.OrderFloor G 28 :=
    fun _ w => order28 b.free b.cap done (by omega) data floor hall hist w
  have f := facts a b (fun Q w => Nat.le_trans (by decide : 27 ≤ 28) (fl Q w))
  have ne38 : Reduction.highCount G ≠ 38 := exclude38 a l f stop done fl
  omega

theorem lower32 (a : Local) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 32 ≤ Reduction.highCount G :=
  Nat.le_trans (by decide : 32 ≤ 33) (reduced33 a nine ten b stop done)

theorem lower31 (a : Local) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 31 ≤ Reduction.highCount G :=
  Nat.le_trans (by decide : 31 ≤ 32) (lower32 a nine ten b stop done)

theorem lower30 (a : Local) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 30 ≤ Reduction.highCount G :=
  Nat.le_trans (by decide : 30 ≤ 31) (lower31 a nine ten b stop done)

theorem lower28 (a : Local) (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (b : Bad G) (stop : NoSigning G) (done : Complete G) : 28 ≤ Reduction.highCount G :=
  Nat.le_trans (by decide : 28 ≤ 30) (lower30 a nine ten b stop done)

end Erdos151.Order67.Master
