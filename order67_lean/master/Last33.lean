import order67_lean.master.Prices33Q9
import order67_lean.master.Window33
import order67_lean.master.Upper33
import order67_lean.master.Prices33Q13
import order67_lean.master.Prices33Q8
import order67_lean.master.Prices33CleanQ6

/-! On the last two excess levels, certify the disjunction of the three
price cuts over the full integer domain. The low-debt cut needs an
additional proof that the exterior has no internal marked edges. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
set_option maxHeartbeats 50000000
set_option maxRecDepth 8192

def possibilities33 (t : Nat) (e d : Int) : Prop :=
  thin33 t e (d-e) ∨ quiet33 e (d-e) ∨
  fits33 p33_q13 p33_q13Root t e d ∨ fits33 p33_q8 p33_q8Root t e d ∨
    (d ≤ e+7 ∧ fits33 p33_clean6 p33_clean6Root t e d)

instance (t : Nat) (e d : Int) : Decidable (possibilities33 t e d) := by
  unfold possibilities33
  infer_instance

theorem low_grid : (List.range 7).all (fun i => (List.range 2).all fun j =>
    (List.range 153).all fun v =>
      let e := 18 + 2*(j : Int)
      decide (possibilities33 (28+i) e (e + (v : Int)))) = true := by decide +kernel

theorem reach33 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 33) (tables : ShortTables) (floor : WitnessCore.OrderFloor G 28)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten) : Window33 G := by
  have k := f.free
  have cap := f.cap
  have bad := f.bad
  have ex := f.individual
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have hi := upper33 k cap stop bad eq tables floor ex nine ten L h ret
  have := f.top
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have room : 67 ≤ 6 + 33 + supportSize G := by omega
  have fl := f.floor
  have lo := f.bottom
  have even := f.even
  have d := internal_le_debt k cap
  have debtHi := debt_upper G
  have cases : possibilities33 (supportSize G) (exc (J G)) (debt G) := by
    have test := low_grid
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at test
    have u := test (supportSize G - 28) (by omega) ((exc (J G)-18)/2).toNat
      (by omega) (debt G-exc (J G)).toNat (by omega)
    rw [show 28+(supportSize G - 28) = supportSize G by omega,
      show 18+2*(((exc (J G)-18)/2).toNat : Int) = exc (J G) by omega,
      show exc (J G)+((debt G-exc (J G)).toNat : Int) = debt G by omega] at u
    exact u
  have paid := force32_payment k cap stop bad (by omega) fl ex (by omega) nine ten ret
  have fees := Selection32.validReduced12 nine ten
  rcases cases with thin|quiet|x|x|⟨sm,x⟩
  · by_cases last : supportSize G = 30 ∧ exc (J G) = 20 ∧ debt G = 29
    · have cost := across_bound (c := p33_q9) k cap tables fl ex (by omega) L fees eq
        p33_q9Root room ⟨hi,by decide +kernel⟩
      have fits : fits33 p33_q9 p33_q9Root (supportSize G) (exc (J G)) (debt G) := by
        rw [last.1,last.2.1,last.2.2]
        decide +kernel
      exact False.elim (exclude (across_price k cap stop eq L h p33_q9_checked p33_q9_private
        cost (actual33 (G := G) fits)) (by rw [p33_q9_upper]; decide) paid)
    left
    unfold thin33 at thin
    unfold remaining33
    by_cases et : exc (J G) ≤ 18
    · have := f.skip et
      omega
    omega
  · exact .inr (pure33 f stop done eq nine ten quiet)
  · have cost := across_bound (c := p33_q13) k cap tables fl ex (by omega) L fees eq
      p33_q13Root room ⟨hi,by decide +kernel⟩
    exact False.elim (exclude (across_price k cap stop eq L h p33_q13_checked p33_q13_private
      cost (actual33 (G := G) x)) (by rw [p33_q13_upper]; decide) paid)
  · have cost := across_bound (c := p33_q8) k cap tables fl ex (by omega) L fees eq
      p33_q8Root room ⟨hi,by decide +kernel⟩
    exact False.elim (exclude (across_price k cap stop eq L h p33_q8_checked p33_q8_private
      cost (actual33 (G := G) x)) (by rw [p33_q8_upper]; decide) paid)
  · have := crossing_identity k
    have := full_le_debt k cap
    have few : crossing G ≤ 7 := by omega
    have cost := across_bound (c := p33_clean6) k cap tables fl ex (by omega) L fees eq
      p33_clean6Root room ⟨hi,by decide +kernel⟩
    exact False.elim (exclude (clean_price few k cap stop eq L h p33_clean6_checked
      p33_clean6_private cost (actual33 (G := G) x)) (by rw [p33_clean6_upper]; decide) paid)

end Erdos151.Order67.Master
