import order67_lean.master.ThinWidth34
import order67_lean.master.Prices34Thin

/-! Above the diagonal t + d = 58 the bare-edge correction works without
a multiplier on the count of inactive neighbours. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

theorem thin34_fits (t : Nat) (e d : Int) (lo : 18 ≤ e)
    (bot : 26 ≤ d) (diag : 58 ≤ (t : Int) + d)
    (loss : loss32 e d ≤ 7*d + 401 ∧ (d = 26 → loss32 e d = 546)) :
    fits33 p34_thin p34_thinRoot t e d := by
  change 100000000 * (3 * loss32 e d) -
    (772450847458 * (t : Int) + 21808475143 * e + 906905084179 * d) +
    48526711859876 - (4 * (0 : Int) * t * (67 - 34 - t) + 0 * e) ≤ 0
  simp only [Int.mul_zero,Int.zero_mul]
  omega

theorem exclude_thin34 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 34) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (size : 28 ≤ supportSize G) (hi : exc (J G) ≤ 24)
    (bot : 26 ≤ debt G) (diag : 58 ≤ (supportSize G : Int) + debt G) : False := by
  have k := f.free
  have cap := f.cap
  have ex := f.individual
  have fl := f.floor
  have top := f.top
  have loss := Across.thin_loss f.bottom hi f.even bot (by have := debt_upper G; omega)
  have fits := thin34_fits _ _ _ f.bottom bot diag loss
  let z : AcrossRates := { p34_thinRoot with lim := 5 }
  have room : 67 ≤ z.lim + p34_thin.H + supportSize G := by
    change 67 ≤ 5 + 34 + supportSize G
    omega
  have hi' : exc (J G) ≤ z.top ∧ z.top ≤ 32 := ⟨hi,by decide +kernel⟩
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment k cap stop f.bad (by omega) fl ex (by omega) nine ten ret
  have width := Across.thin_width34 k cap stop eq loss.1 paid
  have fees := Selection32.validReduced12 nine ten
  have cost := across_bound (c := p34_thin) k cap tables fl ex (by omega) L fees eq z room hi'
  have pure := Across.sum_pure k cap tables fl ex (by omega) L fees eq p34_thinRoot hi' width
  refine exclude (thin_price k cap stop eq L h p34_thin_checked p34_thin_private
    ?_ pure (actual33 (G := G) fits)) (by rw [p34_thin_upper]; decide) paid
  simpa only [z,p34_thinRoot,acrossCost,acrossBill,Int.natCast_zero,Int.zero_mul] using cost

end Erdos151.Order67.Master
