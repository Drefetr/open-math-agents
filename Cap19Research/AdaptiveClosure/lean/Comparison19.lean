import CompareGraph

/-! One more step of the general supporting-line checker. The three
unsigned tables are reconstructed and checked by replay19.py. -/
namespace Erdos151.Cap19
open Finset Erdos151.General Erdos151.GeneralContactEstimates
open Erdos151.GeneralAllowance Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap18
open scoped Classical
noncomputable section
variable {n : ℕ}

def flo18 (m : ℕ) : ℕ :=
  if m < 134 then entry 0x4A348B47345C44542D4153FF3E83D43BE3A939438136C35634132C3193062F32E02CF2BF2AE29D28C27B26A25824823A22B21C20D1FD1EE1DF1D11C41B71AB19E19018417716A15E15114513B13112611C11310A1010F70EE0E60DE0D40CB0C30BB0B20AB0A309B09408D08708007B07406E06806205D05705104C04704303F03A03603202D02A02702402101E01B01801501201101000F00E00D00C00B00A009008007006005004003002001000000000000000000000000000000000000000000000000000000000 m
  else 100000

set_option maxRecDepth 10000 in
set_option maxHeartbeats 20000000 in
theorem floor18 (m : ℕ) : ComparisonEdgeFloor (N := n) 18 m (flo18 m) :=
  advance (C := 18) (child := flo17) (current := flo18) 134
    0x01200F00F00F00E00C00E00E00F00E00D00D00E00C00A00B00B00C00C00B00A00C00D00C00B00B00A00900800800B00A009009007007008008008007008008006007006005007005006006006005006007006004005005005006004004003004003005004003003002004002004003003003002003001001003002003002002001001001002002002002002001001001001002002002002002002002002002002002001001001001001001000000000000000000000000000000000000000000000000000000000000
    0x36138236E35A35736432E31B2F82F62F32E12C02CD2D82B62A428427327026D24222622522321421220F20B1FB1CB1CA1C81BA1C21B419C18F18218016B16016715114F14C12F13512111610D10B0FA0EA0E90EE0DF0D60CE0C00C50BC0B90AC0AA09709609408C08A07B07E06F06E06806206005705905304704603E03D03903703302F02902602302001D01C01901601301000F00E00D00C00B00A009008007006006005004003002001001000000000000000000000000000000000000000000000000000000000
    floor17 (by decide +kernel) (by decide +kernel) (by decide) m

/-- The full comparison at order 147 is impossible. The strict signed
deficiency is at least nineteen for every possible degree. -/
theorem comparison147 (f : ℕ) : ComparisonEdgeFloor (N := n) 19 147 f := by
  apply strict_floor (child := flo18) (by decide) floor18
  have check : ((List.range 20).all fun d =>
      decide (147*(d:ℤ)+19 ≤ 2*((d:ℤ)*d + flo18 (147-d-1)))) = true := by decide +kernel
  intro d hd
  have := of_decide_eq_true (List.all_eq_true.mp check d (List.mem_range.mpr (by omega)))
  norm_num at *
  omega

theorem no_colourable147 {G : SimpleGraph (Fin 147)} (cap : graphCap G 19)
    (good : Colourable G) : False := by
  obtain ⟨c,hc⟩ := good
  have h : GoodColouring (restrict (markedGraph G) univ) c :=
    ⟨hc.1, fun x y z xy yz zx => hc.2 x y z xy.1 yz.1 zx.1⟩
  let t := untrimmed h
  let F := side t false
  have bad := comparison147 (n := 147) (F.edgeFinset.card+1) univ F
    (by simp) (side_triangleFree t false) (fun {_ _} e => e.2) (side_cap_of t false cap)
  omega

#print axioms floor18
#print axioms no_colourable147
end
end Erdos151.Cap19
