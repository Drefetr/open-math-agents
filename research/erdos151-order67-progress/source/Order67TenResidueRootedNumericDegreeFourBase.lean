import Order67TenResidueRootedCaseCheck
import Order67TriangleFreeAtlasEightLevel4
import Order67TriangleFreeAtlasEightLevel7
import Mathlib.Tactic.FinCases

/-! Closed numeric replay of degree-4 rooted residue completions. -/

namespace Erdos151.Order67.TenResidueRooted

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def goodFour : List Nat := [1, 2, 3, 4, 5, 6]

abbrev packedCommon40 : Nat := 79229371458530697400235921695
abbrev packedTouching40 : Nat := 317523898573639890474068543595436048384
abbrev packedCommon46 : Nat := 79229371532317673695074128159
abbrev packedTouching46 : Nat := 317523898573639890471609578198891757568
abbrev packedCommon55 : Nat := 79229371458530697400235918655
abbrev packedTouching55 : Nat := 312082368929356250623329414398515085312
abbrev packedCommon56 : Nat := 1213961781029399385408831
abbrev packedTouching56 : Nat := 312081882782255155188271455993096830976
abbrev packedCommon57 : Nat := 79229371753678602596784341311
abbrev packedTouching57 : Nat := 312259094624312664869215731036717056000
abbrev packedCommon63 : Nat := 1213961781029399385408287
abbrev packedTouching63 : Nat := 317243101918674787544794859146533928960
abbrev packedCommon70 : Nat := 1213961781029347845669207
abbrev packedTouching70 : Nat := 336277334564429234432037219711389270016
abbrev packedCommon76 : Nat := 79228167550225751212704335639
abbrev packedTouching76 : Nat := 339662546687955026173369973484671729664
abbrev packedCommon88 : Nat := 1213740420099423948837151
abbrev packedTouching88 : Nat := 317524182503426881149922732773920997376

def checkOutside (i : Nat) (j : Fin 7) (common touching : Nat) : Bool :=
  checkPair 7 4 (atlasLevel7Rows[i]?.getD #[]) (atlasLevel4Rows[j.val]?.getD #[]) common touching

def checkAt (i : Nat) (j : Fin 7) (common touching : Nat) (widths : List Nat) : Bool :=
  let outside := atlasLevel7Rows[i]?.getD #[]
  let neighbors := atlasLevel4Rows[j.val]?.getD #[]
  checkWidth 7 4 outside neighbors common touching (leaf 7 4 outside neighbors) widths

theorem checkOutside_of_profiles (i : Nat) (j : Fin 7) (common touching : Nat)
    (profiles : List (List Nat))
    (hProfiles : exactWidths 7 4 (atlasLevel4Rows[j.val]?.getD #[])
      (residualRootEdgeBudget 7 4 (atlasLevel7Rows[i]?.getD #[]) (atlasLevel4Rows[j.val]?.getD #[]) 26) = profiles)
    (hCheck : profiles.all (checkAt i j common touching) = true) : checkOutside i j common touching = true := by
  unfold checkOutside checkPair
  dsimp only
  rw [hProfiles]
  exact hCheck

end Erdos151.Order67.TenResidueRooted
