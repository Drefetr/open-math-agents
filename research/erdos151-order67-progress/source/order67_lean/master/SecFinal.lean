import order67_lean.master.SecRows
import order67_lean.master.SecWidth
import order67_lean.master.Prices34Sec2
import order67_lean.master.Prices34Sec3
import order67_lean.master.Edge57

/-! At 28 active vertices there are five inactive lows. The mixed
incidence correction uses the two possible ranges for the number of
mixed high vertices. Both prices cover every remaining excess and debt. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Across
set_option maxRecDepth 8192
set_option maxHeartbeats 30000000

def secFit (c : Book) (z : AcrossRates) (s : Bool) (α : Nat) (e d : Int) : Prop :=
  scale * (3 * loss32 e d) - (c.live * 28 + c.e * e + c.debt * d) + c.one -
    (acrossCost z c.H 28 e - 15000000000 * (countSec s * feeSec s) - (α : Int)*16) ≤ c.f.cut

theorem sec_fits (e d : Int)
    (left : (e = 18 ∧ 26 ≤ d ∧ d ≤ 28) ∨ (e = 20 ∧ d = 28)) :
    secFit p34_sec2 p34_sec2Root true 347196860559 e d ∧
    secFit p34_sec3 p34_sec3Root false 0 e d := by
  have cases : (e=18 ∨ e=20) ∧ (d=26 ∨ d=27 ∨ d=28) := by omega
  unfold secFit
  rcases cases with ⟨(rfl|rfl),rfl|rfl|rfl⟩ <;> first | omega | decide +kernel

theorem exclude_many34 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 34) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (size : 28 ≤ supportSize G) (hi : exc (J G) ≤ 24) (many : 8 ≤ crossing G) : False := by
  have k := f.free
  have cap := f.cap
  have ex := f.individual
  have fl := f.floor
  obtain ⟨sz,left⟩ := residual34 f stop done eq tables nine ten size hi many
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment k cap stop f.bad (by omega) fl ex (by omega) nine ten ret
  have width := sec_width k cap stop eq (by omega) (by omega) paid
  have fees := Selection32.validReduced12 nine ten
  have mark := sec_mark k cap eq sz
  have fits := sec_fits _ _ left
  by_cases few : count (mixedSec G) ≤ 2
  · have room : 67 ≤ p34_sec2Root.lim + p34_sec2.H + supportSize G := by
      change 67 ≤ 5 + 34 + supportSize G
      omega
    have hi' : exc (J G) ≤ p34_sec2Root.top ∧ p34_sec2Root.top ≤ 32 := ⟨hi,by decide +kernel⟩
    have cost := across_bound (c := p34_sec2) k cap tables fl ex (by omega) L fees eq
      p34_sec2Root room hi'
    have pure := sum_sec k cap tables fl ex (by omega) L fees eq p34_sec2Root hi' width
      (show regionSec G true from few)
    refine exclude (sec_price k cap stop eq L h p34_sec2_checked p34_sec2_private
      cost mark pure ?_) (by rw [p34_sec2_upper]; decide) paid
    rw [livePrice,sz]
    exact fits.1
  have room : 67 ≤ p34_sec3Root.lim + p34_sec3.H + supportSize G := by
    change 67 ≤ 5 + 34 + supportSize G
    omega
  have hi' : exc (J G) ≤ p34_sec3Root.top ∧ p34_sec3Root.top ≤ 32 := ⟨hi,by decide +kernel⟩
  have cost := across_bound (c := p34_sec3) k cap tables fl ex (by omega) L fees eq
    p34_sec3Root room hi'
  have pure := sum_sec k cap tables fl ex (by omega) L fees eq p34_sec3Root hi' width
    (show regionSec G false from (show 3 ≤ count (mixedSec G) by omega))
  refine exclude (sec_price k cap stop eq L h p34_sec3_checked p34_sec3_private
    cost mark pure ?_) (by rw [p34_sec3_upper]; decide) paid
  rw [livePrice,sz]
  exact fits.2

end Erdos151.Order67.Master
