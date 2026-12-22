import order67_lean.master.CutLift
import order67_lean.master.Cut1742
import order67_lean.master.Cut1348

/-! For 26 ≤ E ≤ 30, debt at least E + 8 is impossible.
The first certificate bounds the width without the terminal fee.
The second certificate contradicts the weighted deletion payment. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33 CutPrice
variable {G : Host}

set_option maxRecDepth 4096
set_option maxHeartbeats 5000000

private theorem initial_grid : zeroBand b1742 b1742Root 262375856160 26 3 8 12 = true :=
  by decide +kernel

private theorem final_grid : band33 b1348 b1348Root 1136434528012 26 3 8 12 = true :=
  by decide +kernel

theorem exclude_cut26 (f : Facts G) (l : Lower) (tables : ShortTables) (stop : NoSigning G)
    (done : Complete G) (hi : Reduction.highCount G = 34) (fl : WitnessCore.OrderFloor G 28)
    (lo : 26 ≤ exc (J G)) (up : exc (J G) ≤ 30)
    (gap : exc (J G) + 8 ≤ debt G) (dh : debt G ≤ 38) : False := by
  have k := f.free
  have cap := f.cap
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have size : 28 ≤ supportSize G := Nat.le_trans (fl Q w) (WitnessCore.order_le_supportSize w)
  have := support_bound k cap
  have sz : supportSize G ≤ 33 := by omega
  have maxSize : supportSize G + 34 ≤ 67 := by omega
  have room : 67 ≤ 5 + 34 + supportSize G := by omega
  have even := f.even
  have fees := Selection32.validReduced12 l.nine l.ten
  have width : Selection.width G ≤ 1348 := by
    have cost := Across.seven_bound (c := b1742) k cap tables fl f.individual sz L fees hi
      b1742Root room up (by decide) (by omega)
    have cut := zeroBand_sound initial_grid size maxSize lo (by omega) (by omega) gap
      (by omega) (by omega)
    have top : Selection.width G ≤ 1742 := by
      have z : Exterior41.total (fun _ => 26) = 1742 := by decide +kernel
      rw [← z]
      apply Exterior41.total_le
      intro v
      have := degree_split G v
      have := degree_le k cap v
      omega
    have bound := CutPrice.lift f l tables stop sz up hi L h b1742_checked b1742_private top cost cut
    have back : credit b1742Plan G =
        Exterior41.total (fun v => fee28 (Reduction.bareDegree G v)) := rfl
    rw [b1742_upper,wScore,back,exact_width f stop L h] at bound
    unfold scale at bound
    omega
  have cost := Across.seven_bound (c := b1348) k cap tables fl f.individual sz L fees hi
    b1348Root room up (by decide) (by omega)
  have cut := band33_sound final_grid size maxSize lo (by omega) (by omega) gap (by omega) (by omega)
  have bound := CutPrice.lift f l tables stop sz up hi L h b1348_checked b1348_private width cost cut
  rw [show credit b1348Plan G = 0 by rfl,Int.add_zero] at bound
  exact exclude bound (by rw [b1348_upper]; decide)
    (force32_payment k cap stop f.bad (by omega) f.floor f.individual (by omega) l.nine l.ten ret)

end Erdos151.Order67.Master
