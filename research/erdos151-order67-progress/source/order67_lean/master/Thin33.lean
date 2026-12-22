import order67_lean.master.ThinWidth
import order67_lean.master.Prices33Thin

/-! One price for all thirteen remaining thin cells. The comparison recovers
the costs on bare edges at mixed roots before summing at the pure roots. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

theorem thin_fits (t : Nat) (e d : Int) (thin : remaining33 t e (d-e)) :
    fits33 p33_thin p33_thinRoot t e d := by
  unfold remaining33 at thin
  have cells : (t = 28 ∨ t = 29 ∨ t = 30 ∨ t = 32) ∧
      (e = 18 ∨ e = 20) ∧ (d = 26 ∨ d = 27 ∨ d = 28 ∨ d = 29 ∨ d = 30) := by omega
  rcases cells with ⟨(rfl|rfl|rfl|rfl), (rfl|rfl), rfl|rfl|rfl|rfl|rfl⟩ <;>
    first | omega | decide +kernel

theorem exclude_thin {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 33) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (thin : remaining33 (supportSize G) (exc (J G)) (debt G - exc (J G))) : False := by
  have k := f.free
  have cap := f.cap
  have ex := f.individual
  have fl := f.floor
  have fits := thin_fits _ _ _ thin
  have range := thin
  unfold remaining33 at range
  have top : supportSize G ≤ 32 := by omega
  have room : 67 ≤ p33_thinRoot.lim + p33_thin.H + supportSize G := by
    change 67 ≤ 6 + 33 + supportSize G
    omega
  have hi : exc (J G) ≤ p33_thinRoot.top ∧ p33_thinRoot.top ≤ 32 := by
    change exc (J G) ≤ (20 : Int) ∧ (20 : Nat) ≤ 32
    omega
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment k cap stop f.bad (by omega) fl ex (by omega) nine ten ret
  have width := Across.thin_width k cap stop eq thin paid
  have fees := Selection32.validReduced12 nine ten
  have cost := across_bound (c := p33_thin) k cap tables fl ex (by omega) L fees eq
    p33_thinRoot room hi
  have pure := Across.sum_pure k cap tables fl ex (by omega) L fees eq p33_thinRoot hi
    (by omega)
  exact exclude (thin_price k cap stop eq L h p33_thin_checked p33_thin_private
    cost pure (actual33 (G := G) fits)) (by rw [p33_thin_upper]; decide) paid

end Erdos151.Order67.Master
