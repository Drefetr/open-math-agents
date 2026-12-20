import order67_lean.master.Thin34
import order67_lean.master.Prices34Edge57

/-! At total active order plus debt 57 the active-to-inactive contact
term has positive price. Together the two cuts leave only order 28
and debt at most 28 in the branch with at least eight crossings. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

theorem edge57_fits (t : Nat) (e d : Int) (lo : 18 ≤ e) (even : e % 2 = 0)
    (size : 28 ≤ t) (skip : e ≤ 18 → t ≤ 28 ∨ 32 ≤ t)
    (bot : 26 ≤ d) (gap : e + 8 ≤ d) (diag : (t : Int) + d = 57) :
    fits33 p34_edge57 p34_edge57Root t e d := by
  have cells : (t = 28 ∨ t = 29) ∧ (e = 18 ∨ e = 20) ∧ (d = 28 ∨ d = 29) := by omega
  rcases cells with ⟨(rfl|rfl), (rfl|rfl), rfl|rfl⟩ <;> first | omega | decide +kernel

theorem exclude_edge57 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 34) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (size : 28 ≤ supportSize G) (hi : exc (J G) ≤ 24)
    (gap : exc (J G) + 8 ≤ debt G) (diag : 57 ≤ (supportSize G : Int) + debt G) : False := by
  have k := f.free
  have cap := f.cap
  have ex := f.individual
  have fl := f.floor
  have top := f.top
  have bot : 26 ≤ debt G := by have := f.bottom; omega
  by_cases upper : 58 ≤ (supportSize G : Int) + debt G
  · exact exclude_thin34 f stop done eq tables nine ten size hi bot upper
  have loss := Across.thin_loss f.bottom hi f.even bot (by have := debt_upper G; omega)
  have fits := edge57_fits _ _ _ f.bottom f.even size f.skip bot gap (by omega)
  have room : 67 ≤ p34_edge57Root.lim + p34_edge57.H + supportSize G := by
    change 67 ≤ 5 + 34 + supportSize G
    omega
  have hi' : exc (J G) ≤ p34_edge57Root.top ∧ p34_edge57Root.top ≤ 32 := ⟨hi,by decide +kernel⟩
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment k cap stop f.bad (by omega) fl ex (by omega) nine ten ret
  have width := Across.thin_width34 k cap stop eq loss.1 paid
  have fees := Selection32.validReduced12 nine ten
  have cost := across_bound (c := p34_edge57) k cap tables fl ex (by omega) L fees eq
    p34_edge57Root room hi'
  have pure := Across.sum_pure k cap tables fl ex (by omega) L fees eq p34_edge57Root hi' width
  exact exclude (thin_price k cap stop eq L h p34_edge57_checked p34_edge57_private
    cost pure (actual33 (G := G) fits)) (by rw [p34_edge57_upper]; decide) paid

theorem residual34 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 34) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (size : 28 ≤ supportSize G) (hi : exc (J G) ≤ 24) (many : 8 ≤ crossing G) :
    supportSize G = 28 ∧ ((exc (J G) = 18 ∧ 26 ≤ debt G ∧ debt G ≤ 28) ∨
      (exc (J G) = 20 ∧ debt G = 28)) := by
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have gap : exc (J G) + 8 ≤ debt G := by omega
  have limit := exclude_edge57 f stop done eq tables nine ten size hi gap
  have bound : (supportSize G : Int) + debt G < 57 := Int.lt_of_not_ge limit
  have := f.bottom
  have := f.even
  by_cases low : exc (J G) ≤ 18
  · have := f.skip low
    omega
  omega

end Erdos151.Order67.Master
