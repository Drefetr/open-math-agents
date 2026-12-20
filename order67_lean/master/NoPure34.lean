import order67_lean.master.FlexCheck
import order67_lean.master.QuarterSlope34
import order67_lean.master.Rho34
import order67_lean.master.PureFacts34
import order67_lean.master.Flex18_1366_0_7
import order67_lean.master.Flex18_1370_0_7
import order67_lean.master.Flex18_1374_0_7
import order67_lean.master.Flex18_1378_0_3
import order67_lean.master.Flex18_1378_4_7
import order67_lean.master.Flex18_1382_0_3
import order67_lean.master.Flex18_1382_4_5
import order67_lean.master.Flex18_1382_6_6
import order67_lean.master.Flex18_1382_7_7
import order67_lean.master.Flex20_1372_0_9
import order67_lean.master.Flex20_1372_10_14
import order67_lean.master.Flex20_1372_15_18
import order67_lean.master.Flex20_1376_0_9
import order67_lean.master.Flex20_1376_10_14
import order67_lean.master.Flex20_1376_15_16
import order67_lean.master.Flex20_1376_17_17
import order67_lean.master.Flex20_1376_18_18

/-! The last two excess levels in the unmixed 34-high case. The width
is fixed first. The seventeen certificates then cover every possible
integer value of the triangle surplus on the same marked graph. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices Spend34
open Spend34.Sloped.Flex

set_option maxHeartbeats 2000000 in
private theorem all_flex {e w t : Int}
    (window : Sloped.remaining e w) (lower : 0 ≤ t)
    (upper : t ≤ if e = 18 then 7 else 18) :
    ∃ i j : Int, i ≤ t ∧ t ≤ j ∧ Sloped.Flex.Accepts e w i j := by
  obtain ⟨residue,h⟩ := window
  rcases h with ⟨rfl,_,_⟩ | ⟨rfl,_,_⟩
  · simp at upper
    have values : w = 1366 ∨ w = 1370 ∨ w = 1374 ∨ w = 1378 ∨ w = 1382 := by omega
    rcases values with rfl|rfl|rfl|rfl|rfl
    · exact ⟨0,7,by omega,by omega,charge18_1366_0_7⟩
    · exact ⟨0,7,by omega,by omega,charge18_1370_0_7⟩
    · exact ⟨0,7,by omega,by omega,charge18_1374_0_7⟩
    · by_cases b3 : t ≤ 3
      · exact ⟨0,3,by omega,by omega,charge18_1378_0_3⟩
      exact ⟨4,7,by omega,by omega,charge18_1378_4_7⟩
    · by_cases b3 : t ≤ 3
      · exact ⟨0,3,by omega,by omega,charge18_1382_0_3⟩
      by_cases b5 : t ≤ 5
      · exact ⟨4,5,by omega,by omega,charge18_1382_4_5⟩
      by_cases b6 : t ≤ 6
      · exact ⟨6,6,by omega,by omega,charge18_1382_6_6⟩
      exact ⟨7,7,by omega,by omega,charge18_1382_7_7⟩
  · simp at upper
    have values : w = 1372 ∨ w = 1376 := by omega
    rcases values with rfl|rfl
    · by_cases b9 : t ≤ 9
      · exact ⟨0,9,by omega,by omega,charge20_1372_0_9⟩
      by_cases b14 : t ≤ 14
      · exact ⟨10,14,by omega,by omega,charge20_1372_10_14⟩
      exact ⟨15,18,by omega,by omega,charge20_1372_15_18⟩
    · by_cases b9 : t ≤ 9
      · exact ⟨0,9,by omega,by omega,charge20_1376_0_9⟩
      by_cases b14 : t ≤ 14
      · exact ⟨10,14,by omega,by omega,charge20_1376_10_14⟩
      by_cases b16 : t ≤ 16
      · exact ⟨15,16,by omega,by omega,charge20_1376_15_16⟩
      by_cases b17 : t ≤ 17
      · exact ⟨17,17,by omega,by omega,charge20_1376_17_17⟩
      exact ⟨18,18,by omega,by omega,charge20_1376_18_18⟩

theorem noPure34 {G : Host} (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34) (c : crossing G = 0)
    (hi : exc (J G) ≤ 22) : False := by
  have p := exterior_of_zero f stop done h c
  have win := debt_range a l f stop done h p hi
  have level : exc (J G) ≤ 20 := by
    unfold Sloped.remaining at win
    omega
  obtain ⟨low,high⟩ := rho34 a f p level
  obtain ⟨i,j,le,ge,price⟩ := all_flex win low high
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  exact Sloped.Flex.exclude f stop done h p src.pure
    (quarter_root a l f stop done p level low)
    (quarter_slope a l f stop done p level low)
    (fun _ hv => kbounds a f p level hv)
    (link_total f p) (cost_total (strict_total a f p level))
    rfl rfl le ge price


end Erdos151.Order67.Master
