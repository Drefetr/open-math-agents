import order67_lean.master.FrontRows35
import order67_lean.master.Many35
import order67_lean.master.Prices35Front1
import order67_lean.master.Prices35Front2
import order67_lean.master.Prices35Front3

/-! The remaining crossing intervals at 35 highs. The exterior charge
changes when the exposed set has one vertex or at least eight vertices. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private def fitFront (c : Book) (a : AcrossRates) (s : FrontRates)
    (t n : Nat) (e d : Int) : Prop :=
  scale * (3 * loss32 e d) - (c.live * t + c.e * e + c.debt * d) + c.one -
    (acrossCost a c.H t e + exteriorCost s n) ≤ c.f.cut

private instance (c : Book) (a : AcrossRates) (s : FrontRates)
    (t n : Nat) (e d : Int) : Decidable (fitFront c a s t n e d) := by
  unfold fitFront
  infer_instance

private theorem closeFront {G : Host} {c : Book} {a : AcrossRates} {s : FrontRates}
    (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 35) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (hi : exc (J G) ≤ 22)
    (loss : loss32 (exc (J G)) (debt G) ≤ 8 * debt G + 446)
    (checked : Frontier35Checked c a s) (ok : PrivOK c)
    (H : c.H = 35) (top : a.top = 24) (neg : weightedUpper c < 0)
    (room : 67 ≤ a.lim + c.H + supportSize G)
    (fits : fitFront c a s (supportSize G) (count (exposed G)) (exc (J G)) (debt G)) : False := by
  have k := f.free
  have cap := f.cap
  have fl := f.floor
  have ex := f.individual
  have size := f.top
  have keyH := eq.trans H.symm
  have hi' : exc (J G) ≤ a.top ∧ a.top ≤ 32 := by omega
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment k cap stop f.bad (by omega) fl ex (by omega) nine ten ret
  have width : 1326 ≤ Selection.width G := by
    have := Across.width35_paid k cap stop eq paid
    have := (Selection.width_even G).2
    omega
  have fees := Selection32.validReduced12 nine ten
  have cost := across_bound (c := c) k cap tables fl ex (by omega) L fees keyH a room hi'
  have pure := sum_boost35 k cap tables fl ex (by omega) L fees keyH a hi' width
  exact exclude (frontier35_price k cap stop done keyH H room L h checked ok
    cost pure (loss := loss32 (exc (J G)) (debt G)) fits) neg paid

private theorem boundsFront {e d : Int} {t n : Nat}
    (lo : 18 ≤ e) (hi : e ≤ 22) (even : e % 2 = 0) (gap : e + 8 ≤ d)
    (diag : (t : Int) + d ≤ 59) (size : 28 ≤ t) (endT : t ≤ 31)
    (skip : e ≤ 18 → t ≤ 28 ∨ 32 ≤ t) (lowN : 32 ≤ n + t) (highN : n ≤ 39)
    (lim : 9*(n:Int) + t - 32 ≤ 2*(d-e + ((n:Int)*n)/3)) :
    loss32 e d ≤ 8*d + 446 ∧
    (if 8 ≤ n then fitFront p35_front1 p35_front1Root p35_front1Ext t n e d
     else if 2 ≤ n then fitFront p35_front2 p35_front2Root p35_front2Ext t n e d
     else fitFront p35_front3 p35_front3Root p35_front3Ext t n e d) := by
  have grid : [18,20,22].all (fun i => (List.range 6).all fun j =>
      (List.range 4).all fun k => (List.range 40).all fun m =>
        let u := 28+k
        let x := 26 + (j : Int)
        decide (i + 8 ≤ x → (u : Int) + x ≤ 59 → (i ≤ 18 → u ≤ 28 ∨ 32 ≤ u) →
          32 ≤ m + u → 9*(m:Int) + u - 32 ≤ 2*(x-i + ((m:Int)*m)/3) →
          loss32 i x ≤ 8*x + 446 ∧
          (if 8 ≤ m then fitFront p35_front1 p35_front1Root p35_front1Ext u m i x
           else if 2 ≤ m then fitFront p35_front2 p35_front2Root p35_front2Ext u m i x
           else fitFront p35_front3 p35_front3Root p35_front3Ext u m i x))) = true := by decide +kernel
  have mem : e ∈ [18,20,22] := by simp; omega
  have chk := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    grid e mem) (d-26).toNat (List.mem_range.mpr (by omega))) (t-28)
    (List.mem_range.mpr (by omega))) n (List.mem_range.mpr (by omega))
  dsimp only at chk
  rw [show 26 + ((d-26).toNat : Int) = d by omega,show 28+(t-28)=t by omega] at chk
  exact of_decide_eq_true chk gap diag skip lowN lim

theorem exclude_frontier35 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 35) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (size : 28 ≤ supportSize G) (endT : supportSize G ≤ 31)
    (hi : exc (J G) ≤ 22) (diag : (supportSize G:Int) + debt G ≤ 59)
    (many : 8 ≤ crossing G) : False := by
  have sub := inactive_exposed f.free f.cap done
  have cover := Across.inactive_count f.free f.cap
  have upper : supportSize G + count (exposed G) ≤ 67 := by
    refine Nat.le_trans ?_ (Nat.le_of_eq (count_all 67))
    exact count_disjoint_le (fun _ _ => trivial) (fun _ _ => trivial)
      (fun _ a x => x.1 a)
  have gap := crossing_identity f.free
  have fullBound := full_le_debt f.free f.cap
  have ext := (exposedTuran f.free f.cap stop done eq).1
  obtain ⟨loss, fits⟩ := boundsFront (n := count (exposed G)) f.bottom hi f.even (by omega)
    diag size endT f.skip (by omega) (by omega) (by omega)
  by_cases large : 8 ≤ count (exposed G)
  · rw [if_pos large] at fits
    exact closeFront f stop done eq tables nine ten hi loss
      p35_front1_checked p35_front1_private rfl rfl
      (by rw [p35_front1_upper]; decide) (by change 67 ≤ 4 + 35 + supportSize G; omega) fits
  rw [if_neg large] at fits
  by_cases small : 2 ≤ count (exposed G)
  · rw [if_pos small] at fits
    exact closeFront f stop done eq tables nine ten hi loss
      p35_front2_checked p35_front2_private rfl rfl
      (by rw [p35_front2_upper]; decide) (by change 67 ≤ 4 + 35 + supportSize G; omega) fits
  rw [if_neg small] at fits
  exact closeFront f stop done eq tables nine ten hi loss
    p35_front3_checked p35_front3_private rfl rfl
    (by rw [p35_front3_upper]; decide) (by change 67 ≤ 1 + 35 + supportSize G; omega) fits

theorem exclude_frontier35_all {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 35) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (size : 28 ≤ supportSize G) (endT : supportSize G = 32 → 22 ≤ exc (J G))
    (hi : exc (J G) ≤ 22) (diag : (supportSize G:Int) + debt G ≤ 59)
    (many : 8 ≤ crossing G) : False := by
  refine exclude_frontier35 f stop done eq tables nine ten size ?_ hi diag many
  have := f.top
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  omega

theorem exclude_many35 {G : Host} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 35) (tables : ShortTables)
    (nine : Selection32.Nine34) (ten : ComparisonFloors.Ten)
    (floor : WitnessCore.OrderFloor G 28) (size : 28 ≤ supportSize G)
    (endT : supportSize G = 32 → 22 ≤ exc (J G))
    (hi : exc (J G) ≤ 32) (db : debt G ≤ 57) (many : 8 ≤ crossing G) : False := by
  obtain ⟨small,diag⟩ := residual_many35 f stop done eq tables nine ten floor size hi db many
  exact exclude_frontier35_all f stop done eq tables nine ten size endT small diag many

#print axioms exclude_many35
end Erdos151.Order67.Master
