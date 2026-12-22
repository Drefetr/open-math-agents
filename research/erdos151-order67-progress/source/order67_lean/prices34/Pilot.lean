import order67_lean.prices34.Chains
import Price01
import Price02

namespace Erdos151.Order67.Prices34

set_option maxRecDepth 4096
set_option maxHeartbeats 4000000

def pilot : List Point :=
  points.filter fun p => decide (p.e = 18 ∧ p.c = 0 ∧ p.width ≤ 1366)

theorem pilot_points :
    pilot.length = 38 ∧ Step.p01.cells = pilot ∧ Step.p02.cells = pilot := by
  decide +kernel

theorem pilot_values :
    price01.cap = 27 ∧ price01.low = -4760 ∧ price01.rawMax = 1287515835893 ∧
    price01.num = 1287577715893 ∧ price01.nextCap = 6 ∧
    price02.cap = 6 ∧ price02.low = -7037 ∧ price02.rawMax = -1000000000001186 ∧
    price02.num = -999999908520186 ∧ price02.nextCap = -5000 := by decide +kernel

theorem pilot_first {p : Point} {b : Int} (hp : p ∈ pilot)
    (h : Realizes price01 p b (Listed price01Blocks)) : b ≤ 6 := by
  rw [← pilot_points.2.1] at hp
  exact bound (a := price01) Step.p01.valid (Step.at_cell hp) (fun _ => listed_good) h

theorem pilot_second {p : Point} {b : Int} (hp : p ∈ pilot)
    (h : Realizes price02 p b (Listed price02Blocks)) : b ≤ -5000 := by
  rw [← pilot_points.2.2] at hp
  exact bound (a := price02) Step.p02.valid (Step.at_cell hp) (fun _ => listed_good) h

theorem pilot_exclusion {p : Point} {b : Int} (hp : p ∈ pilot)
    (hb : 0 ≤ b) (start : b ≤ 27)
    (first : b ≤ 27 → Realizes price01 p b (Listed price01Blocks))
    (second : b ≤ 6 → Realizes price02 p b (Listed price02Blocks)) : False := by
  have h := pilot_second hp (second (pilot_first hp (first start)))
  omega

end Erdos151.Order67.Prices34
