import order67_lean.master.Prices35Many26
import order67_lean.master.SecWidth

/-! The width bound at excess 26 to 30 includes the two units
recovered by parity. The price is valid for every active order
between 28 and 32 and debt at most 57. -/
namespace Erdos151.Order67.Master.Across
open Reduction Exterior41 Lower33 LowerPrices
open scoped Classical
open private sec_local_fee from order67_lean.master.SecWidth
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

variable {G : Host} {r : V → Nat}

theorem width35_paid (k : K4Free G) (cap : Cap G) (stop : NoSigning G)
    (h : Reduction.highCount G = 35)
    (paid : 87 * 1336 ≤ wScore G r (loss32 (exc (J G)) (debt G))) :
    83430 + 3 * (446 + 8 * debt G - loss32 (exc (J G)) (debt G)) ≤
      63 * Selection.width G := by
  have bound : width3 G r ≤ 3 * Selection.width G := by
    unfold width3 Selection.width
    rw [← total_mul]
    apply total_le
    intro v
    simp only [LowerPrices.width]
    split <;> split <;> omega
  have fee : Exterior41.total (fun v =>
      8*((degree G v:Int) + Reduction.bareDegree G v - 18 - keep (high G v) 3 +
        keep (active G v) (5 - (Reduction.bareDegree G v:Int)))) ≤
      Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := by
    apply total_le
    intro v
    have dc := degree_le k cap v
    have sp := degree_split G v
    have pure : Reduction.bareDegree G v ≤ 8 ∨ degree G v = Reduction.bareDegree G v := by
      by_cases t : Reduction.bareDegree G v ≤ 8
      · exact Or.inl t
      · exact Or.inr (heavy_pure k stop (by omega))
    have lf := sec_local_fee (degree G v) (Reduction.bareDegree G v) dc (by omega) pure
    unfold keep high
    by_cases a : active G v
    · have low := WitnessCore.active_low k cap a
      simp only [if_pos a]
      split at lf <;> split <;> omega
    · simp only [if_neg a]
      split at lf <;> split <;> omega
  have fixed : Exterior41.total (fun _ => (18:Int)) = 67*18 := by
    simpa [keep,count_all] using total_keep (fun _ => True) 18
  change count (high G) = 35 at h
  rw [total_mul,total_add,total_sub,total_sub,fixed,total_keep,h,← debt_eq] at fee
  unfold wScore at paid
  unfold Selection.width at *
  omega

end Erdos151.Order67.Master.Across

namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem bounds26 {e d : Int} {t : Nat}
    (lo : 26 ≤ e) (hi : e ≤ 30) (even : e % 2 = 0) (gap : e + 8 ≤ d) (top : d ≤ 57)
    (size : 28 ≤ t) (endT : t ≤ 32) :
    loss32 e d ≤ 8*d + 446 ∧ fits33 p35_many26 p35_many26Root t e d := by
  have grid : [26,28,30].all (fun i => (List.range 24).all fun j =>
      (List.range 5).all fun k =>
        let u := 28+k
        let x := 34 + (j : Int)
        decide (i + 8 ≤ x → loss32 i x ≤ 8*x + 446 ∧
          fits33 p35_many26 p35_many26Root u i x)) = true := by decide +kernel
  have mem : e ∈ [26,28,30] := by simp; omega
  have chk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp grid e mem)
    (d-34).toNat (List.mem_range.mpr (by omega))) (t-28) (List.mem_range.mpr (by omega))
  dsimp only at chk
  rw [show 34 + ((d-34).toNat : Int) = d by omega,show 28+(t-28)=t by omega] at chk
  exact of_decide_eq_true chk gap

theorem exclude_many26_35 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 35) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (size : 28 ≤ supportSize G) (lo : 26 ≤ exc (J G)) (hi : exc (J G) ≤ 30)
    (db : debt G ≤ 57) (gap : exc (J G) + 8 ≤ debt G) : False := by
  have k := f.free
  have cap := f.cap
  have fl := f.floor
  have ex := f.individual
  have size' := support_bound k cap
  obtain ⟨loss,fits⟩ := bounds26 lo hi f.even gap db size (by omega)
  have room : 67 ≤ p35_many26Root.lim + p35_many26.H + supportSize G := by
    change 67 ≤ 4 + 35 + supportSize G
    omega
  have hi' : exc (J G) ≤ p35_many26Root.top ∧ p35_many26Root.top ≤ 32 := ⟨hi,by decide +kernel⟩
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment k cap stop f.bad (by omega) fl ex (by omega) nine ten ret
  have width : 1326 ≤ Selection.width G := by
    have := Across.width35_paid k cap stop eq paid
    have := (Selection.width_even G).2
    omega
  have fees := Selection32.validReduced12 nine ten
  have cost := across_bound (c := p35_many26) k cap tables fl ex (by omega) L fees eq
    p35_many26Root room hi'
  have pure := sum_boost35 k cap tables fl ex (by omega) L fees eq p35_many26Root hi' width
  exact exclude (boost35_price k cap stop eq L h p35_many26_checked p35_many26_private
    cost pure (actual33 (G := G) fits)) (by rw [p35_many26_upper]; decide) paid

end Erdos151.Order67.Master
