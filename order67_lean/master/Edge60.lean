import order67_lean.master.Many26
import order67_lean.master.Prices35Edge60

/-! At a marked cut of size at least eight, the strengthened
width debit also works throughout excess 18 to 24. -/

namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem bounds60 {e d : Int} {t : Nat}
    (lo : 18 ≤ e) (hi : e ≤ 24) (even : e % 2 = 0) (gap : e + 8 ≤ d) (top : d ≤ 57)
    (diag : 60 ≤ (t : Int) + d) (size : 28 ≤ t) (endT : t ≤ 32) :
    loss32 e d ≤ 8*d + 446 ∧ fits33 p35_edge60 p35_edge60Root t e d := by
  have grid : [18,20,22,24].all (fun i => (List.range 32).all fun j =>
      (List.range 5).all fun k =>
        let u := 28+k
        let x := 26 + (j : Int)
        decide (i + 8 ≤ x → 60 ≤ (u : Int) + x → loss32 i x ≤ 8*x + 446 ∧
          fits33 p35_edge60 p35_edge60Root u i x)) = true := by decide +kernel
  have mem : e ∈ [18,20,22,24] := by simp; omega
  have chk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp grid e mem)
    (d-26).toNat (List.mem_range.mpr (by omega))) (t-28) (List.mem_range.mpr (by omega))
  dsimp only at chk
  rw [show 26 + ((d-26).toNat : Int) = d by omega,show 28+(t-28)=t by omega] at chk
  exact of_decide_eq_true chk gap diag

theorem exclude_edge60_35 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 35) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (size : 28 ≤ supportSize G) (lo : 18 ≤ exc (J G)) (hi : exc (J G) ≤ 24)
    (db : debt G ≤ 57) (gap : exc (J G) + 8 ≤ debt G)
    (diag : 60 ≤ (supportSize G : Int) + debt G) : False := by
  have k := f.free
  have cap := f.cap
  have fl := f.floor
  have ex := f.individual
  have size' := support_bound k cap
  obtain ⟨loss,fits⟩ := bounds60 lo hi f.even gap db diag size (by omega)
  have room : 67 ≤ p35_edge60Root.lim + p35_edge60.H + supportSize G := by
    change 67 ≤ 4 + 35 + supportSize G
    omega
  have hi' : exc (J G) ≤ p35_edge60Root.top ∧ p35_edge60Root.top ≤ 32 := ⟨hi,by decide +kernel⟩
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment k cap stop f.bad (by omega) fl ex (by omega) nine ten ret
  have width : 1326 ≤ Selection.width G := by
    have := Across.width35_paid k cap stop eq paid
    have := (Selection.width_even G).2
    omega
  have fees := Selection32.validReduced12 nine ten
  have cost := across_bound (c := p35_edge60) k cap tables fl ex (by omega) L fees eq
    p35_edge60Root room hi'
  have pure := sum_boost35 k cap tables fl ex (by omega) L fees eq p35_edge60Root hi' width
  exact exclude (boost35_price k cap stop eq L h p35_edge60_checked p35_edge60_private
    cost pure (actual33 (G := G) fits)) (by rw [p35_edge60_upper]; decide) paid

end Erdos151.Order67.Master
