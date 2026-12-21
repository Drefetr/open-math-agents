import order67_lean.master.Prices36SmallE34
import order67_lean.master.SevenRows
import order67_lean.master.CutBounds

/-! At excess 34 use the full marked cut, including the contributions
of all bare and marked incidences to the active debt. -/
namespace Erdos151.Order67.Master.Low36
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

set_option maxRecDepth 4096
set_option maxHeartbeats 12000000

private theorem grid : (List.range 19).all (fun i =>
    let p := p36_small34
    let d := 39+(i:Int)
    decide (scale * (3*loss32 34 d) - (p.live*30+p.e*34+p.debt*d) + p.one -
      acrossCost p36_small34Root p.H 30 34 ≤ p.f.cut)) = true := by decide +kernel

theorem at34 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 36) (fl : WitnessCore.OrderFloor G 28)
    (sz : supportSize G = 30) (five : 5 ≤ crossing G) (few : crossing G ≤ 7)
    (db : debt G ≤ 57) (e : exc (J G) = 34) : False := by
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have ample : 67 ≤ 1 + 36 + supportSize G := by omega
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have inputs := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment f.free f.cap stop f.bad (by omega) f.floor f.individual
    (by omega) l.nine l.ten ret
  have cost := Across.seven_bound (c := p36_small34) f.free f.cap a.paths fl f.individual
    (by omega) L (Selection32.validReduced12 l.nine l.ten) h p36_small34Root ample
    (show exc (J G) ≤ 34 by omega) (by decide +kernel) db
  have cut : scale * (3 * loss32 (exc (J G)) (debt G)) - livePrice p36_small34 G +
      p36_small34.one - acrossCost p36_small34Root p36_small34.H (supportSize G) (exc (J G))
      ≤ p36_small34.f.cut := by
    have ok := of_decide_eq_true (List.all_eq_true.mp grid (debt G - 39).toNat
      (List.mem_range.mpr (by omega)))
    unfold livePrice
    rw [sz,e]
    rwa [show 39+((debt G-39).toNat:Int) = debt G by omega] at ok
  exact LowerPrices.exclude (seven_price_bound (clean := true) (fun _ => few) f.free f.cap stop h L inputs
    p36_small34_checked p36_small34_private cost cut) (by rw [p36_small34_upper]; decide) paid

end Erdos151.Order67.Master.Low36
