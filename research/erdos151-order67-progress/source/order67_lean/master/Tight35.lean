import order67_lean.master.SevenRows
import order67_lean.master.ShortPayment35
import order67_lean.master.Prices35E34
import order67_lean.master.Prices35E42
import order67_lean.master.Prices35E44
import order67_lean.master.Prices35CleanE32
import order67_lean.master.Prices35CleanE42

/-! Five prices for large excess. At 42 the payment can be reduced
when the order limits the number of live deletions. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private theorem grid35at34 : band33 p35_e34 p35_e34Root 482165532576 34 4 8 23 = true :=
  by decide +kernel

private theorem grid35at44 : band33 p35_e44 p35_e44Root 1207902952004 44 3 8 13 = true :=
  by decide +kernel

private theorem clean32 : band33 p35_clean32 p35_clean32Root 157123743702464 32 5 0 25 31 = true :=
  by decide +kernel

private theorem clean42 : band33 p35_clean42 p35_clean42Root 310499825615616 42 2 0 15 31 = true :=
  by decide +kernel

private theorem short_grid {t : Nat} {d : Int} (size : 28 ≤ t) (top : t ≤ 32)
    (lo : 50 ≤ d) (hi : d ≤ 57) :
    scale * (3 * shortCost t d) - (p35_e42.live * t + p35_e42.e * 42 + p35_e42.debt * d)
      + p35_e42.one - acrossCost p35_e42Root p35_e42.H t 42 ≤ p35_e42.f.cut := by
  have grid : (List.range 5).all (fun i => (List.range 8).all fun j =>
      let t := 28+i
      let d := 50+(j : Int)
      decide (scale * (3 * shortCost t d) - (p35_e42.live * t + p35_e42.e * 42 + p35_e42.debt * d)
        + p35_e42.one - acrossCost p35_e42Root p35_e42.H t 42 ≤ p35_e42.f.cut)) = true :=
    by decide +kernel
  simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq] at grid
  have price := grid (t-28) (by omega) (d-50).toNat (by omega)
  rwa [show 28+(t-28) = t by omega,show 50+((d-50).toNat : Int) = d by omega] at price

theorem tight35 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (eq : Reduction.highCount G = 35) (floor : WitnessCore.OrderFloor G 28) :
    debt G ≤ 57 ∧ exc (J G) ≤ 52 ∧
    (8 ≤ crossing G → exc (J G) ≤ 32) ∧
    (crossing G ≤ 7 → exc (J G) ≤ 30 ∨ 46 ≤ exc (J G)) := by
  obtain ⟨hi,db⟩ := debt35 f stop done eq floor l.nine l.ten
  refine ⟨db,hi,?_⟩
  have k := f.free
  have cap := f.cap
  have even := f.even
  have tables := a.paths
  have ex := f.individual
  obtain ⟨r,L,ret,sat⟩ := completedLinks k
  have h := contact_inputs small_census k cap stop done (L := L) ⟨ret,sat⟩
  obtain ⟨Q,w⟩ := noncolourable_iff_witness.mp f.bad
  have size : 28 ≤ supportSize G := Nat.le_trans (floor Q w) (WitnessCore.order_le_supportSize w)
  have maxSize : supportSize G + 35 ≤ 67 := eq ▸ f.top
  have top : supportSize G ≤ 32 := by omega
  have room : 67 ≤ 4 + 35 + supportSize G := by omega
  have paid := force32_payment k cap stop f.bad (by omega) f.floor ex (by omega) l.nine l.ten ret
  have fees := Selection32.validReduced12 l.nine l.ten
  have := crossing_identity k
  have := full_le_debt k cap
  have := crossing_nonneg G
  constructor
  · intro many
    apply Int.le_of_not_gt
    intro large
    by_cases b : exc (J G) ≤ 40
    · have cost := Across.seven_bound (c := p35_e34) k cap tables floor ex (by omega) L fees eq
        p35_e34Root room (show exc (J G) ≤ 40 by omega) (by decide +kernel) db
      have cut := band33_sound grid35at34 size maxSize (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      exact exclude (seven_price_bound (clean := false) (by simp) k cap stop eq L h
        p35_e34_checked p35_e34_private cost cut) (by rw [p35_e34_upper]; decide) paid
    by_cases c : exc (J G) ≤ 42
    · have cost := Across.seven_bound (c := p35_e42) k cap tables floor ex (by omega) L fees eq
        p35_e42Root room (show exc (J G) ≤ 42 by omega) (by decide +kernel) db
      have exactE : exc (J G) = 42 := by omega
      have short := short_payment35 f l stop floor top exactE db ret
      have cut := short_grid size top (show 50 ≤ debt G by omega) db
      rw [← exactE] at cut
      exact exclude (seven_price_bound (clean := false) (by simp) k cap stop eq L h
        p35_e42_checked p35_e42_private cost cut) (by rw [p35_e42_upper]; decide) short
    · have cost := Across.seven_bound (c := p35_e44) k cap tables floor ex (by omega) L fees eq
        p35_e44Root room (show exc (J G) ≤ 48 by omega) (by decide +kernel) db
      have cut := band33_sound grid35at44 size maxSize (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      exact exclude (seven_price_bound (clean := false) (by simp) k cap stop eq L h
        p35_e44_checked p35_e44_private cost cut) (by rw [p35_e44_upper]; decide) paid
  · intro few
    apply Classical.byContradiction
    intro middle
    have := small_cut_bounds k cap stop done few
    have small : 31 ≤ supportSize G := by omega
    have ample : 67 ≤ 1 + 35 + supportSize G := by omega
    by_cases b : exc (J G) ≤ 40
    · have cost := Across.seven_bound (c := p35_clean32) k cap tables floor ex (by omega) L fees eq
        p35_clean32Root ample (show exc (J G) ≤ 40 by omega) (by decide +kernel) db
      have cut := band33_sound clean32 small maxSize (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      exact exclude (seven_price_bound (fun _ => few) k cap stop eq L h
        p35_clean32_checked p35_clean32_private cost cut) (by rw [p35_clean32_upper]; decide) paid
    · have cost := Across.seven_bound (c := p35_clean42) k cap tables floor ex (by omega) L fees eq
        p35_clean42Root ample (show exc (J G) ≤ 44 by omega) (by decide +kernel) db
      have cut := band33_sound clean42 small maxSize (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega)
      exact exclude (seven_price_bound (fun _ => few) k cap stop eq L h
        p35_clean42_checked p35_clean42_private cost cut) (by rw [p35_clean42_upper]; decide) paid

end Erdos151.Order67.Master
