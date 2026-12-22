import order67_lean.master.H38LiteWidth
import order67_lean.master.H38LiteCheck
import order67_lean.master.H38FullCheck
import order67_lean.master.H38LiteBand24x1304
import order67_lean.master.H38LiteBand24x1330
import order67_lean.master.H38LiteBand24x1356
import order67_lean.master.H38LiteBand24x1366
import order67_lean.master.H38LiteBand24x1372
import order67_lean.master.H38LiteBand24x1376
import order67_lean.master.H38LiteBand24x1380
import order67_lean.master.H38LiteBand24x1388
import order67_lean.master.H38LiteBand24x1490
import order67_lean.master.H38FullBand24x1330
import order67_lean.master.H38FullBand24x1356
import order67_lean.master.H38FullBand24x1362
import order67_lean.master.H38FullBand24x1366
import order67_lean.master.H38FullBand24x1368
import order67_lean.master.H38FullBand24x1370
import order67_lean.master.H38FullBand24x1372
import order67_lean.master.H38FullBand24x1376
import order67_lean.master.H38FullBand24x1380
import order67_lean.master.H38FullBand24x1388
import order67_lean.master.H38FullBand24x1490

/-! Thirty-eight high vertices. With one inactive low and no mixed high,
the inactive vertex can account for any positive cut. With exactly one
mixed high and all lows active, the argument uses a cut of size at most seven. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

theorem inactive38sharp (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 38) (fl : WitnessCore.OrderFloor G 28)
    (sz : supportSize G = 28) (pure : Small35.Pure G)
    (five : 5 ≤ crossing G) (lo : 24 ≤ exc (J G)) : False := by
  by_cases old : 26 ≤ exc (J G)
  · exact inactive38 l f stop done h fl sz pure five old
  have start := H38Lite.width l f stop done h fl lo (by omega)
  have data : H38Lite.Data G 29 24 := H38Lite.geometry f pure h sz (by decide) lo five (by omega)
  have last := data.width
  have parity := data.parity
  have run := @H38Lite.exclude G 29 24
  by_cases w0 : Selection.width G ≤ 1304
  · exact @run 1280 1304 l f stop done data fl
      (by omega) (by omega) H38Lite.Band24x1304.check
  by_cases w1 : Selection.width G ≤ 1330
  · exact @run 1306 1330 l f stop done data fl
      (by omega) (by omega) H38Lite.Band24x1330.check
  by_cases w2 : Selection.width G ≤ 1356
  · exact @run 1332 1356 l f stop done data fl
      (by omega) (by omega) H38Lite.Band24x1356.check
  by_cases w3 : Selection.width G ≤ 1366
  · exact @run 1358 1366 l f stop done data fl
      (by omega) (by omega) H38Lite.Band24x1366.check
  by_cases w4 : Selection.width G ≤ 1372
  · exact @run 1368 1372 l f stop done data fl
      (by omega) (by omega) H38Lite.Band24x1372.check
  by_cases w5 : Selection.width G ≤ 1376
  · exact @run 1374 1376 l f stop done data fl
      (by omega) (by omega) H38Lite.Band24x1376.check
  by_cases w6 : Selection.width G ≤ 1380
  · exact @run 1378 1380 l f stop done data fl
      (by omega) (by omega) H38Lite.Band24x1380.check
  by_cases w7 : Selection.width G ≤ 1388
  · exact @run 1382 1388 l f stop done data fl
      (by omega) (by omega) H38Lite.Band24x1388.check
  exact @run 1390 1490 l f stop done data fl
      (by omega) (by omega) H38Lite.Band24x1490.check

theorem smallCut38sharp (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 38) (fl : WitnessCore.OrderFloor G 28)
    (few : crossing G ≤ 7) (lo : 24 ≤ exc (J G))
    (fullfloor : supportSize G = 29 → 26 ≤ exc (J G)) :
    crossing G = 0 ∧ supportSize G = 29 := by
  by_cases old : 28 ≤ exc (J G)
  · exact smallCut38 l f stop done h fl few old
  have top := f.top
  have := f.even
  have start := H38Lite.width l f stop done h fl lo (by omega)
  rcases small_cut_bounds f.free f.cap stop done few with zero|⟨five,one,size⟩
  · exact ⟨zero.1,by omega⟩
  exfalso
  have k := f.free
  have cap := f.cap
  by_cases sz : supportSize G = 28
  · apply inactive38sharp l f stop done h fl sz _ five (by omega)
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
  have more := fullfloor size
  obtain ⟨data,_,last,parity⟩ := H38Full.geometry (z := 31) (top := 24)
    f stop h size (by decide) (by decide) (by omega) five few one
  have run := @H38Full.exclude G 31 24
  by_cases w0 : Selection.width G ≤ 1330
  · exact @run 1280 1330 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1330.check
  by_cases w1 : Selection.width G ≤ 1356
  · exact @run 1332 1356 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1356.check
  by_cases w2 : Selection.width G ≤ 1362
  · exact @run 1358 1362 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1362.check
  by_cases w3 : Selection.width G ≤ 1366
  · exact @run 1364 1366 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1366.check
  by_cases w4 : Selection.width G ≤ 1368
  · exact @run 1368 1368 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1368.check
  by_cases w5 : Selection.width G ≤ 1370
  · exact @run 1370 1370 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1370.check
  by_cases w6 : Selection.width G ≤ 1372
  · exact @run 1372 1372 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1372.check
  by_cases w7 : Selection.width G ≤ 1376
  · exact @run 1374 1376 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1376.check
  by_cases w8 : Selection.width G ≤ 1380
  · exact @run 1378 1380 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1380.check
  by_cases w9 : Selection.width G ≤ 1388
  · exact @run 1382 1388 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1388.check
  exact @run 1390 1490 l f stop done data fl
      (by omega) (by omega) H38Full.Band24x1490.check

end Erdos151.Order67.Master
