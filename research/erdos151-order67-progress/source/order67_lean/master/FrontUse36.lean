import order67_lean.master.FrontGrid36

/-! The exterior and high-root inequalities use the same link data.
For each applicable price, its negative upper bound contradicts
the weighted deletion payment. -/
namespace Erdos151.Order67.Master.Front36
open Reduction Exterior41 Lower33 LowerPrices

def Certified (v : CutData) : Prop :=
  ∃ c : Book, c.H = 36 ∧ v = readCut c v.a v.s ∧ v.a.lim = 3 ∧ v.a.top ≤ 32 ∧
    Frontier36Checked c v.a v.s ∧ PrivOK c ∧ weightedUpper c < 0

private theorem closeFront {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 36) (tables : ShortTables) (size' : 28 ≤ supportSize G)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (loss : loss32 (exc (J G)) (debt G) ≤ 8 * debt G + 508)
    (v : CutData) (valid : Certified v)
    (hit : fits v (supportSize G) (count (exposed G)) (exc (J G)) (debt G)) : False := by
  obtain ⟨c,H,eqv,lim,top,checked,ok,neg⟩ := valid
  let a := v.a
  have room : 67 ≤ a.lim + c.H + supportSize G := by unfold a; omega
  have hi : exc (J G) ≤ v.a.top := hit.1
  rw [eqv] at hit
  have fits := hit.2
  simp only [readCut,← H] at fits
  have k := f.free
  have cap := f.cap
  have fl := f.floor
  have ex := f.individual
  have size := f.top
  have keyH := eq.trans H.symm
  have hi' : exc (J G) ≤ a.top ∧ a.top ≤ 32 := by unfold a; omega
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment k cap stop f.bad (by omega) fl ex (by omega) nine ten ret
  have width : 1322 ≤ Selection.width G := by
    have := Across.width36_paid k cap stop eq paid
    have := (Selection.width_even G).2
    omega
  have fees := Selection32.validReduced12 nine ten
  have cost := across_bound (c := c) k cap tables fl ex (by omega) L fees keyH a room hi'
  have pure := sum_boost36 k cap tables fl ex (by omega) L fees keyH a hi' width
  exact exclude (frontier36_price k cap stop done keyH H room L h checked ok
    cost pure (loss := loss32 (exc (J G)) (debt G)) fits) neg paid


theorem apply_prices {G : Host} (a : Local) (l : Lower) (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 36)
    (floor : WitnessCore.OrderFloor G 28) (hi : exc (J G) ≤ 32) (db : debt G ≤ 57)
    (many : 8 ≤ crossing G)
    (valid : ∀ v ∈ [price1,price2,price3,price4,price5,price6,price7,price8], Certified v) :
    remaining (supportSize G) (count (exposed G)) (exc (J G)) (debt G) := by
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have top := f.top
  have sub := inactive_exposed f.free f.cap done
  have cover := Across.inactive_count f.free f.cap
  have upper : supportSize G + count (exposed G) ≤ 67 := by
    refine Nat.le_trans ?_ (Nat.le_of_eq (count_all 67))
    exact count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ a x => x.1 a)
  have gap := crossing_identity f.free
  have fullBound := full_le_debt f.free f.cap
  have ext := (exposedTuran36 f.free f.cap stop done eq).1
  obtain ⟨five,big,cut⟩ := exposed_size36 f.free f.cap stop done eq
  obtain ⟨loss,h⟩ := bounds (n := count (exposed G)) f.bottom hi f.even (by omega)
    db size (by omega) f.skip (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  rcases h with h|other
  · exact h
  exfalso
  have no := closeFront f stop done eq a.paths size l.nine l.ten loss
  rcases other with h|h|h|h|h|h|h|h
  · exact no price1 (valid price1 (by simp)) h
  · exact no price2 (valid price2 (by simp)) h
  · exact no price3 (valid price3 (by simp)) h
  · exact no price4 (valid price4 (by simp)) h
  · exact no price5 (valid price5 (by simp)) h
  · exact no price6 (valid price6 (by simp)) h
  · exact no price7 (valid price7 (by simp)) h
  · exact no price8 (valid price8 (by simp)) h

end Erdos151.Order67.Master.Front36
