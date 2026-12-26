import Comparison20
open Erdos151.Cap20 (flo19 floor19)

/-! One more step of the general supporting-line checker. The three
unsigned tables are reconstructed and checked by verify.py. -/
namespace Erdos151.Cap21
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap18
open scoped Classical
noncomputable section
variable {n : ℕ}

def flo20 (m : ℕ) : ℕ :=
  if m < 160 then entry 0x63661B5FF5E35C85AD59257956054652F5164FE4E64D04BB4A549047A46344E43842340D3F83E23CD3BA3A839638337035D34A3373243123002EE2DD2CD2BC2AD29E28E27E26D25F2502412322222132051F61E91DC1CF1C31B61AA19F19418A17F17416815D15314A14013612B12111710E1050FB0F20EA0E10D80D00C70C00B90B20AB0A409D09608F08908207D07707106B06506005A05505104C04804403F03B03703202F02C02902602302001D01A01701401301201101000F00E00D00C00B00A009008007006005004003002001000000000000000000000000000000000000000000000000000000000000000 m
  else 100000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem floor20 (m : ℕ) : ComparisonEdgeFloor (N := n) 20 m (flo20 m) :=
  advance (C := 20) (child := flo19) (current := flo20) 160
    0x04F01100F00F00F00D01000F00F01000E00E00E01001000F00F00E00D00E00C00D00C00D00B00B00D00E00D00C00C00B00A00A00A00A00800900900B00A00B00900A00900800A009008007007007008007006008007008007007007007008007007006007006006007006005005003004005004005005004003004003005005004004003004003002003003004003003002001002001003003002003002001001001001002002002002002002001001001001002002002002002002002002002002002002001001001001001001001000000000000000000000000000000000000000000000000000000000000000000
    0x00A4CA4D94C14A94B746746444E42643541F40A3D33C03BE3AB3A93A638238F36C36934635233E30E2EF2EE2EC2DB2D82D52C42B32A22AB28E27E25625423924322A2272241FF1FD1FA1F71E91DB1C31C01BC19D19B18618417816D16315115014614413112F12611611411210810C0FC0ED0EB0DC0D40D20CF0C10BF0AC0A60A509E09C09108F08D08207C07207106B06906705E05C05004C04B04304204103C03803402E02B02802502201F01E01B01801501201101000F00E00D00C00B00A009008007007006005004003002001001000000000000000000000000000000000000000000000000000000000000000
    floor19 (by decide +kernel) (by decide +kernel) (by decide) m

/-- The full comparison at order 179 is impossible. The strict signed
deficiency is positive for every possible degree. -/
theorem comparison179 (f : ℕ) : ComparisonEdgeFloor (N := n) 21 179 f := by
  apply strict_floor (child := flo20) (by decide) floor20
  have check : ((List.range 22).all fun d =>
      decide (179*(d:ℤ)+1 ≤ 2*((d:ℤ)*d + flo20 (179-d-1)))) = true := by decide +kernel
  intro d hd
  have := of_decide_eq_true (List.all_eq_true.mp check d (List.mem_range.mpr (by omega)))
  norm_num at *
  omega

theorem no_colourable179 {G : SimpleGraph (Fin 179)} (cap : graphCap G 21)
    (good : Colourable G) : False := by
  obtain ⟨c,hc⟩ := good
  have h : GoodColouring (restrict (markedGraph G) univ) c :=
    ⟨hc.1, fun x y z xy yz zx => hc.2 x y z xy.1 yz.1 zx.1⟩
  let t := untrimmed h
  let F := side t false
  have bad := comparison179 (n := 179) (F.edgeFinset.card+1) univ F
    (by simp) (side_triangleFree t false) (fun {_ _} e => e.2) (side_cap_of t false cap)
  omega

#print axioms floor20
#print axioms no_colourable179
end
end Erdos151.Cap21
