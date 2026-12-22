import order67_lean.master.PlainUse35

/-! Cover all widths at internal excess 26 through 42 and trim the
two preceding excess levels with the same interval prices. -/
namespace Erdos151.Order67.Master.Spend35
open Reduction Exterior41 Lower33 LowerPrices Sloped
variable {G : Host}

theorem apply_plain35 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 35) (fl : WitnessCore.OrderFloor G 28)
    (p : Exterior G) (hi : exc (J G) ≤ 52)
    (cert0 : Sloped.Accepts 22 160 0 1358 1 1)
    (cert1 : Sloped.Accepts 22 160 1362 1362 1 1)
    (cert2 : Sloped.Accepts 22 160 1366 1366 1 1)
    (cert3 : Sloped.Accepts 24 160 1358 1364 1 1)
    (cert4 : Sloped.Accepts 24 160 1368 1368 1 1)
    (cert5 : Sloped.Accepts 24 160 1372 1372 1 1)
    (cert6 : Sloped.Accepts 26 160 1366 1370 1 1)
    (cert7 : Sloped.Accepts 28 160 1336 1354 2 2)
    (cert8 : Sloped.Accepts 28 160 1356 1364 2 2)
    (cert9 : Sloped.Accepts 28 160 1366 1368 2 2)
    (cert10 : Sloped.Accepts 34 160 1338 1354 3 5)
    (cert11 : Sloped.Accepts 40 160 1310 1336 3 5) :
    Viable (exc (J G)) (debt G) (Selection.width G) ∧ remaining (exc (J G)) (Selection.width G) := by
  have v := viable35 l f stop done h p hi
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  refine ⟨v,?_⟩
  apply narrow35 v
  · have price := skip35 l f stop done h fl p src.pure cert0
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert1
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert2
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert3
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert4
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert5
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert6
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert7
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert8
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert9
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert10
    simp [hitCap,missCap] at price
    omega
  · have price := skip35 l f stop done h fl p src.pure cert11
    simp [hitCap,missCap] at price
    omega

end Erdos151.Order67.Master.Spend35
