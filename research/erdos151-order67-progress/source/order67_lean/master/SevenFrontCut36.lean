import order67_lean.master.Upper36
import order67_lean.master.SevenFrontRows36

/-! Validate the width and payment constraints of a contiguous even
excess band. At order 28 and cut eight the exposed set must have
size at least eleven by the exterior Turán bound. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

set_option maxRecDepth 8192
set_option maxHeartbeats 15000000

private def exposure36 (t : Nat) (e d : Int) : Nat :=
  if t = 28 ∧ d = e + 8 then 11 else 31 - t

private theorem exposure36_le (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 36) :
    exposure36 (supportSize G) (exc (J G)) (debt G) ≤ count (exposed G) := by
  have := Across.inactive_count f.free f.cap
  have := inactive_exposed f.free f.cap done
  unfold exposure36
  split
  · next h =>
    have := crossing_identity f.free
    have := full_le_debt f.free f.cap
    have z := (exposedTuran36 f.free f.cap stop done eq).1
    apply Nat.le_of_not_gt
    intro small
    have scan : (List.range 11).all (fun n => decide
        (3 ≤ n → 2 * (8 + ((n:Int)*n)/3) < 9*(n:Int) - 3)) = true := by decide +kernel
    have b := of_decide_eq_true (List.all_eq_true.mp scan (count (exposed G))
      (List.mem_range.mpr small))
    have := b (by omega)
    omega
  omega

def checkFront36 (c : Book) (a : AcrossRates) (s : FrontRates) (start : Int)
    (num : Nat) : Bool :=
  (List.range num).all fun i =>
    let e := start + 2*(i : Int)
    (List.range (50-e).toNat).all fun j =>
      let d := e + 8 + (j : Int)
      (List.range 4).all fun k =>
        let t := 28 + k
        decide (63 * 1289 < 83358 + 3 * (446 + 8 * d - loss32 e d) ∧
          scale * (3 * loss32 e d) - (c.live * t + c.e * e + c.debt * d) + c.one -
            (acrossCost a c.H t e + s.unit * exposure36 t e d) ≤ c.f.cut)

theorem closeFrontBand36 {c : Book} {a : AcrossRates} {s : FrontRates}
    {start : Int} {num : Nat} (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (eq : Reduction.highCount G = 36) (floor : WitnessCore.OrderFloor G 28)
    (tables : ShortTables) (l : Lower) (size : 28 ≤ supportSize G) (top : supportSize G ≤ 31)
    (gap : exc (J G) + 8 ≤ debt G) (db : debt G ≤ 57)
    (b : SevenFront36Checked c a s) (ok : PrivOK c) (neg : weightedUpper c < 0)
    (check : checkFront36 c a s start num = true)
    (H : c.H = 36) (room : 67 ≤ a.lim + c.H + supportSize G)
    (zero : a.hi = 0) (ext : s.ext = 0) (pos : 0 ≤ s.unit)
    (lo : start ≤ exc (J G)) (hi : exc (J G) < start + 2*(num:Int))
    (even : (exc (J G)-start)%2 = 0) (up : exc (J G) ≤ a.top) (small : a.top ≤ 52) :
    False := by
  simp only [checkFront36,List.all_eq_true,List.mem_range,decide_eq_true_eq] at check
  have u := check ((exc (J G)-start)/2).toNat (by omega)
  rw [show start+2*(((exc (J G)-start)/2).toNat : Int) = exc (J G) by omega] at u
  have v := u (debt G-exc (J G)-8).toNat (by omega)
  rw [show exc (J G)+8+((debt G-exc (J G)-8).toNat : Int) = debt G by omega] at v
  have z := v (supportSize G-28) (by omega)
  rw [show 28+(supportSize G-28) = supportSize G by omega] at z
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have h := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment f.free f.cap stop f.bad (by omega) f.floor f.individual
    (by omega) l.nine l.ten ret
  have width : 1290 ≤ Selection.width G := by
    have := Across.width36_paid f.free f.cap stop eq paid
    omega
  have cost := Across.zero_bound (c := c) (r := r) f.free f.cap (eq.trans H.symm) a room zero
  have pure := sum_pureSeven36 f.free f.cap tables floor f.individual (by omega) L
    (Selection32.validReduced12 l.nine l.ten) (eq.trans H.symm) a up small db width
  refine exclude (sevenFront36_price f.free f.cap stop done (eq.trans H.symm) H room L h b ok
    cost pure ?_) neg paid
  have bound := Int.mul_le_mul_of_nonneg_left
    (Int.ofNat_le.mpr (exposure36_le f stop done eq)) pos
  unfold livePrice exteriorCost
  rw [ext,Int.natCast_zero,Int.zero_mul,Int.sub_zero]
  omega

end Erdos151.Order67.Master
