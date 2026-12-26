import Comparison19
open Erdos151.Cap19 (flo18 floor18)

/-! One more step of the general supporting-line checker. The three
unsigned tables are reconstructed and checked by verify.py. -/
namespace Erdos151.Cap20
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap18
open scoped Classical
noncomputable section
variable {n : ℕ}

def flo19 (m : ℕ) : ℕ :=
  if m < 147 then entry 0x56854E53551D5044EC4D34BD4A648E47545D44542E4184023ED3D73C23AF39C38937636234F33C3293163022F02E02D02BF2AE29D28C27B26A25A24A23C22D21F2122031F41E71D91CB1BD1AF1A219418917D17216615B15114813E13412911F11610E1040FA0F00E70DF0D60CE0C60BD0B50AD0A60A009909208C08507E07807206D06706105B05605004C04804303F03B03603202E02B02802502201F01C01901601301201101000F00E00D00C00B00A009008007006005004003002001000000000000000000000000000000000000000000000000000000000000 m
  else 100000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem floor19 (m : ℕ) : ComparisonEdgeFloor (N := n) 19 m (flo19 m) :=
  advance (C := 19) (child := flo18) (current := flo19) 147
    0x01200E01100F01000E01001000E00D00C00C00C00E00E00E00C00C00E00C00E00D00C00C00C00C00B00900B00C00C00A00A00A00900700800800900A00800900A008007008007006006007006004007007008006007008008006006005006007007005003004005005004003004003003004004004003002004002003003003003002001001002002003003002002001001001002002002002002002001001001001002002002002002002002002002002002002001001001001001001000000000000000000000000000000000000000000000000000000000000000
    0x4124473FA40A3E23F13B83A53B43B03AB39638134C3393263333202EF2FC2CE2CC2CA2B92A829729429E27225524725224323423123921E20F1F51DC1E51CD1B61BF1BC1A41A219F19217C17917E15714D13A14112E11C11311A11110F0FE0EE0E60EC0F00E00D10C90C70C40B70B50AD0A009909209108F08008307807206C06606506305D05404F04704304203D03C03803302D02A02702402101E01D01A01701401101000F00E00D00C00B00A009008007006006005004003002001001000000000000000000000000000000000000000000000000000000000000
    floor18 (by decide +kernel) (by decide +kernel) (by decide) m

/-- The full comparison at order 162 is impossible. The strict signed
deficiency is positive for every possible degree. -/
theorem comparison162 (f : ℕ) : ComparisonEdgeFloor (N := n) 20 162 f := by
  apply strict_floor (child := flo19) (by decide) floor19
  have check : ((List.range 21).all fun d =>
      decide (162*(d:ℤ)+1 ≤ 2*((d:ℤ)*d + flo19 (162-d-1)))) = true := by decide +kernel
  intro d hd
  have := of_decide_eq_true (List.all_eq_true.mp check d (List.mem_range.mpr (by omega)))
  norm_num at *
  omega

theorem no_colourable162 {G : SimpleGraph (Fin 162)} (cap : graphCap G 20)
    (good : Colourable G) : False := by
  obtain ⟨c,hc⟩ := good
  have h : GoodColouring (restrict (markedGraph G) univ) c :=
    ⟨hc.1, fun x y z xy yz zx => hc.2 x y z xy.1 yz.1 zx.1⟩
  let t := untrimmed h
  let F := side t false
  have bad := comparison162 (n := 162) (F.edgeFinset.card+1) univ F
    (by simp) (side_triangleFree t false) (fun {_ _} e => e.2) (side_cap_of t false cap)
  omega

#print axioms floor19
#print axioms no_colourable162
end
end Erdos151.Cap20
