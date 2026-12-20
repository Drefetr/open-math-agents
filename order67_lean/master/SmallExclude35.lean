import order67_lean.master.SmallEarly35
import order67_lean.master.SmallBig28x35
import order67_lean.master.SmallBig46x35
import order67_lean.master.SmallBig48x35
import order67_lean.master.Upper35
import order67_lean.master.SevenRows

/-! At 31 active vertices the smallest crossing costs at least five.
This fixes the order in the comparison and raises the minimum active
debt by five above the induced excess. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

namespace Small35
private def grid (p : Book) (a : AcrossRates) (start : Int) (steps : Nat) : Bool :=
  (List.range steps).all fun i =>
    let e := start + 2*(i : Int)
    (List.range (53-e).toNat).all fun j =>
      let d := e + 5 + (j : Int)
      decide (scale * (3*loss32 e d) - (p.live*31+p.e*e+p.debt*d) + p.one -
        acrossCost a p.H 31 e ≤ p.f.cut)

private theorem checked {p : Book} {a : AcrossRates} {start : Int} {steps : Nat}
    (t : grid p a start steps = true) (sz : supportSize G = 31)
    (lo : start ≤ exc (J G)) (hi : exc (J G) < start+2*(steps:Int))
    (pe : (exc (J G) - start) % 2 = 0) (d : exc (J G) + 5 ≤ debt G) (u : debt G ≤ 57) :
    scale * (3*loss32 (exc (J G)) (debt G)) - livePrice p G + p.one -
      acrossCost a p.H (supportSize G) (exc (J G)) ≤ p.f.cut := by
  simp only [grid,List.all_eq_true,List.mem_range,decide_eq_true_eq] at t
  have z := t ((exc (J G)-start)/2).toNat (by omega)
  rw [show start + 2 * (((exc (J G) - start) / 2).toNat : Int) = exc (J G) by omega] at z
  have q := z (debt G - exc (J G) - 5).toNat (by omega)
  rw [show exc (J G) + 5 + ((debt G - exc (J G) - 5).toNat : Int) = debt G by omega] at q
  unfold livePrice
  rw [sz]
  exact q

set_option maxRecDepth 4096
set_option maxHeartbeats 10000000
private theorem g28 : grid small35_clean28 small35_clean28Root 28 2 = true := by decide +kernel
private theorem g46 : grid small35_clean46 small35_clean46Root 46 1 = true := by decide +kernel
private theorem g48 : grid small35_clean48 small35_clean48Root 48 3 = true := by decide +kernel

theorem late (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 35) (sz : supportSize G = 31)
    (ex : 28 ≤ exc (J G) ∧ exc (J G) ≤ 30 ∨ 46 ≤ exc (J G))
    (few : crossing G ≤ 7) : False := by
  obtain ⟨maxE,maxD⟩ := debt35 f stop done h fl l.nine l.ten
  have := small_cut_bounds f.free f.cap stop done few
  have := crossing_identity f.free
  have := full_le_debt f.free f.cap
  have d : exc (J G) + 5 ≤ debt G := by omega
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have src := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment f.free f.cap stop f.bad (by omega)
    f.floor f.individual (by omega) l.nine l.ten ret
  have pe := f.even
  have ample : 67 ≤ 1 + 35 + supportSize G := by omega
  have fees := Selection32.validReduced12 l.nine l.ten
  rcases ex with first | last
  · have cost := Across.seven_bound (c := small35_clean28) f.free f.cap tables fl f.individual
      (by omega) L fees h small35_clean28Root ample first.2 (by decide +kernel) maxD
    have cut := checked g28 sz first.1 (by omega) (by omega) d maxD
    exact exclude (seven_price_bound (clean := true) (fun _ => few) f.free f.cap stop h L src
      small35_clean28_checked small35_clean28_private cost cut)
      (by rw [small35_clean28_upper]; decide) paid
  by_cases right : exc (J G) = 46
  · have cost := Across.seven_bound (c := small35_clean46) f.free f.cap tables fl f.individual
      (by omega) L fees h small35_clean46Root ample (Int.le_of_eq right) (by decide +kernel) maxD
    have cut := checked g46 sz last (by omega) (by omega) d maxD
    exact exclude (seven_price_bound (clean := true) (fun _ => few) f.free f.cap stop h L src
      small35_clean46_checked small35_clean46_private cost cut)
      (by rw [small35_clean46_upper]; decide) paid
  have cost := Across.zero_bound (c := small35_clean48) (r := r) f.free f.cap h
    small35_clean48Root ample (by decide +kernel)
  have cut := checked g48 sz (by omega) (by omega) (by omega) d maxD
  exact exclude (clean_price few f.free f.cap stop h L src small35_clean48_checked
    small35_clean48_private cost cut) (by rw [small35_clean48_upper]; decide) paid

end Small35

theorem exclude_small31 (f : Facts G) (l : Lower) (tables : ShortTables)
    (stop : NoSigning G) (done : Complete G) (fl : WitnessCore.OrderFloor G 28)
    (h : Reduction.highCount G = 35) (sz : supportSize G = 31)
    (ex : exc (J G) ≤ 30 ∨ 46 ≤ exc (J G)) (few : crossing G ≤ 7) : False := by
  by_cases low : exc (J G) ≤ 26
  · exact exclude_small31_early f l tables stop done h sz low few
  have := f.even
  exact Small35.late f l tables stop done fl h sz (by omega) few

end Erdos151.Order67.Master
