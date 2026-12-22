import order67_lean.master.H38LowCheck
import order67_lean.master.H38LowBand24x1354
import order67_lean.master.H38LowBand24x1364
import order67_lean.master.H38LowBand24x1370
import order67_lean.master.H38LowBand24x1376
import order67_lean.master.H38LowBand24x1379
import order67_lean.master.H38LowBand24x1382
import order67_lean.master.H38LowBand24x1388
import order67_lean.master.H38LowBand24x1490
import order67_lean.master.H38MixedCheck
import order67_lean.master.H38MixedBand24x1311
import order67_lean.master.H38MixedBand24x1354
import order67_lean.master.H38MixedBand24x1364
import order67_lean.master.H38MixedBand24x1374
import order67_lean.master.H38MixedBand24x1382
import order67_lean.master.H38MixedBand24x1490

/-! Thirty-eight high vertices. With one inactive low and no mixed high,
the inactive vertex can account for any positive cut. With exactly one
mixed high and all lows active, the argument uses a cut of size at most seven. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem inactive38 (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 38) (fl : WitnessCore.OrderFloor G 28)
    (sz : supportSize G = 28) (pure : Small35.Pure G)
    (five : 5 ≤ crossing G) (lo : 26 ≤ exc (J G)) : False := by
  have start : 0 ≤ Selection.width G := by
    rw [← total_zero]
    exact Exterior41.total_le fun v => by omega
  have data : H38Low.Data G 31 24 := H38Low.geometry f pure h sz (by decide) lo five (by omega)
  have last := data.width
  have run := @H38Low.exclude G 31 24
  by_cases w0 : Selection.width G ≤ 1354
  · exact @run 0 1354 l f stop done data fl
      (by omega) (by omega) H38Low.Band24x1354.check
  by_cases w1 : Selection.width G ≤ 1364
  · exact @run 1354 1364 l f stop done data fl
      (by omega) (by omega) H38Low.Band24x1364.check
  by_cases w2 : Selection.width G ≤ 1370
  · exact @run 1364 1370 l f stop done data fl
      (by omega) (by omega) H38Low.Band24x1370.check
  by_cases w3 : Selection.width G ≤ 1376
  · exact @run 1370 1376 l f stop done data fl
      (by omega) (by omega) H38Low.Band24x1376.check
  by_cases w4 : Selection.width G ≤ 1379
  · exact @run 1376 1379 l f stop done data fl
      (by omega) (by omega) H38Low.Band24x1379.check
  by_cases w5 : Selection.width G ≤ 1382
  · exact @run 1379 1382 l f stop done data fl
      (by omega) (by omega) H38Low.Band24x1382.check
  by_cases w6 : Selection.width G ≤ 1388
  · exact @run 1382 1388 l f stop done data fl
      (by omega) (by omega) H38Low.Band24x1388.check
  exact @run 1388 1490 l f stop done data fl
      (by omega) (by omega) H38Low.Band24x1490.check

theorem smallCut38 (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 38) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) (lo : 28 ≤ exc (J G)) :
    crossing G = 0 ∧ supportSize G = 29 := by
  have top := f.top
  rcases small_cut_bounds f.free f.cap stop done few with zero|⟨five,one,size⟩
  · exact ⟨zero.1,by omega⟩
  exfalso
  have k := f.free
  have cap := f.cap
  by_cases sz : supportSize G = 28
  · apply inactive38 l f stop done h fl sz _ five (by omega)
    have card : count (Selection.inactive G) = 1 := by
      have := Across.inactive_count k cap
      omega
    intro v y
    apply Classical.byContradiction
    intro bad
    have hit : exposed G v := by
      refine ⟨fun a => Nat.not_lt_of_ge (WitnessCore.active_low k cap a) y,
        WitnessCore.support_iff_degree_pos.mpr ?_⟩
      have := degree_split G v
      omega
    have extra : count (Selection.inactive G) + count (fun u => u = v) ≤ count (exposed G) := by
      refine count_disjoint_le ?_ (fun _ e => e.symm ▸ hit) (fun _ i e => i.2 (e.symm ▸ y))
      intro u i
      have a : ¬ 6 ≤ Reduction.bareDegree G u := i.2
      have := degree_ge k cap done u
      have := degree_split G u
      exact ⟨i.1,WitnessCore.support_iff_degree_pos.mpr (by omega)⟩
    rw [count_singleton] at extra
    have := (exterior_mass k stop few).1
    omega
  have size : supportSize G = 29 := by omega
  obtain ⟨data,start,last,_⟩ := H38Mixed.geometry (z := 33) (top := 24)
    f stop h size (by decide) (by decide) (by omega) five few one
  have run := @H38Mixed.exclude G 33 24
  by_cases w0 : Selection.width G ≤ 1311
  · exact @run 0 1311 l f stop done data fl
      (by omega) (by omega) H38Mixed.Band24x1311.check
  by_cases w1 : Selection.width G ≤ 1354
  · exact @run 1311 1354 l f stop done data fl
      (by omega) (by omega) H38Mixed.Band24x1354.check
  by_cases w2 : Selection.width G ≤ 1364
  · exact @run 1354 1364 l f stop done data fl
      (by omega) (by omega) H38Mixed.Band24x1364.check
  by_cases w3 : Selection.width G ≤ 1374
  · exact @run 1364 1374 l f stop done data fl
      (by omega) (by omega) H38Mixed.Band24x1374.check
  by_cases w4 : Selection.width G ≤ 1382
  · exact @run 1374 1382 l f stop done data fl
      (by omega) (by omega) H38Mixed.Band24x1382.check
  exact @run 1382 1490 l f stop done data fl
      (by omega) (by omega) H38Mixed.Band24x1490.check

end Erdos151.Order67.Master
