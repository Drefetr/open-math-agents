import Witness16.Pressure
import order67_lean.master.PathSixteen
import order67_lean.master.PathTransfer

/-!
For order 27 and excess 14, all light neighbours must occur on any
forced path. The sharp small-core order here is 17, so the omitted
set may have size ten. No pivot test or placement is required.
-/
namespace Erdos151.Witness16
open Order67 Order67.Reduction Order67.Exterior41 Order67.PathRank
open Order67.LowerDensity Order67.Lower33 Order67.Master

variable {Q H : Host} {u v x y z : V}

theorem diamond (k : K4Free Q) (m : Minimal Q) : LightDiamond Q := by
  intro w i j t dw di dj dt wi wj wt ij it
  have hi := small_diamond k m w i wi dw di
  by_contra ne
  have lo := count_lt (T := fun s => Q.adj w s ∧ Q.adj i s ∧ degree Q s = 8)
    (S := fun s => s = j) (fun _ h => h.symm ▸ ⟨wj,ij,dj⟩)
    (v := t) ⟨wt,it,dt⟩ (Ne.symm ne)
  rw [count_singleton] at lo
  omega

private theorem gain_limits : ∀ d : Fin 12,
    (5 ≤ d.val → gain d.val 1 + 1524 * (8 - (d.val : Int)) ≤ 4776) ∧
    (4 ≤ d.val → gain d.val 2 + 1524 * (8 - (d.val : Int)) ≤ 6354) := by
  decide +kernel

private theorem price_path (k : K4Free Q) (p : PathCore Q H v x y z)
    (sz : order Q = 27) (ex : exc Q = 14) (top : ∀ u, degree Q u ≤ 11) :
    1524 * loss Q H ≤ 1524 * 14 - 760 * (24 - (count (omitted Q H) : Int)) +
      2 * 4776 + 6354 := by
  have num := omitted_size p.subQ
  obtain ⟨M,s⟩ := extend_path p (k.mono p.subQ) (by omega)
  have cap (w) := Nat.le_trans (degree_mono p.subQ w) (top w)
  have bill := extension_rank p k s (priceTests s.free s.minimal) (fun w => by have := cap w; omega)
  have size := p.outside_size
  obtain ⟨a,b,c⟩ := p.path_bounds k
  have point (w) :
      (5 ≤ degree H w → gain (degree H w) 1 + 1524 * (8 - (keptDegree Q H w : Int)) ≤ 4776) ∧
      (4 ≤ degree H w → gain (degree H w) 2 + 1524 * (8 - (keptDegree Q H w : Int)) ≤ 6354) := by
    have u := cap w
    have l := kept_mono p.subQ w
    have e := gain_limits ⟨degree H w,by omega⟩
    dsimp only at e
    omega
  have left := (point x).1 a
  have mid := (point y).2 b
  have right := (point z).1 c
  have lost := p.loss_bound_path
  unfold outsideExcess at bill
  omega

private theorem incompatible {r h : Nat} {e delta : Int}
    (lo : 2 ≤ r) (hi : r ≤ 10) (turan : 3 * e ≤ (r : Int) * r)
    (light : r = 10 → h ≤ 1 → e ≤ 31)
    (lower : 8 * (r : Int) + 2 * (h : Int) - 2 * e ≤ delta)
    (upper : 1524 * delta ≤ 1524 * 14 - 760 * (24 - (r : Int)) + 2 * 4776 + 6354) :
    False := by
  have cases : r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 ∨ r = 6 ∨ r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10 :=
    by omega
  rcases cases with h|h|h|h|h|h|h|h|h <;> subst r <;> omega

/-- On an order-27 candidate, omitting a second light vertex is incompatible
with both the loss on the omitted cut and the rank of the prescribed core. -/
theorem light_covered (k : K4Free Q) (m : Minimal Q)
    (sz : order Q = 27) (ex : exc Q = 14) (top : ∀ u, degree Q u ≤ 11) :
    LightCovered Q := by
  intro v _ x y z bp u vu du
  by_contra out
  obtain ⟨H,p⟩ := bp.core m
  have two := two_omitted (Q := Q) (H := H) ⟨⟨_,vu⟩,p.centre⟩
    ⟨⟨_,Q.symm vu⟩,p.omitted k vu du out⟩ vu
  have big := path_sixteen (p.critical k) p.xy p.yz p.xz p.path.ne
  have num := omitted_size p.subQ
  have eight : MinEight Q := fun _ e => WitnessCore.minimum_degree k m e
  apply incompatible two (by omega) (omitted_turan k H) _ (omitted_internal eight H)
    (price_path k p sz ex top)
  intro ten few
  obtain ⟨b,edges,bound⟩ := omitted_light (H := H) eight (diamond k m) (by omega) (by omega)
  have cases : omittedHeavy Q H = 0 ∨ omittedHeavy Q H = 1 := by omega
  rcases cases with h|h <;> rw [h,ten] at edges bound <;> omega

end Erdos151.Witness16
