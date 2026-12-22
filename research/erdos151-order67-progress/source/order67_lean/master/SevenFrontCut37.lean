import order67_lean.master.SevenFrontRows37
import order67_lean.master.Paid37
import order67_lean.master.CutBounds

/-! Validate the debt and excess band at a fixed order. A positive
width price is used only on the branch below the stated ceiling. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

def checkFront37 (c : Book) (a : AcrossRates) (s : FrontRates)
    (n : Nat) (start : Int) (num m : Nat) (u : Int) : Bool :=
  decide (c.H = 37 ∧ a.lim + n = 30 ∧ a.hi = 0 ∧ s.ext = 0 ∧ s.unit = 0) &&
  (List.range num).all fun i =>
    let e := start + 2*(i : Int)
    (List.range (50-e).toNat).all fun j =>
      let d := e + 8 + (j : Int)
      decide (e ≤ a.top ∧ e ≤ 88 ∧
        63 * (widthFloor37 a.top - 1) < 83358 + 3 * (422 + 8 * d - loss32 e d) ∧
        scale * (3 * loss32 e d) - (c.live * n + c.e * e + c.debt * d) + c.one -
          (acrossCost a c.H n e - (m : Int) * u) ≤ c.f.cut)

theorem closeFrontBand37 {c : Book} {a : AcrossRates} {s : FrontRates}
    {n : Nat} {start : Int} {num m : Nat} {w u : Int} (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 37)
    (floor : WitnessCore.OrderFloor G 28) (tables : ShortTables) (l : Lower)
    (gap : exc (J G) + 8 ≤ debt G) (db : debt G ≤ 57)
    (b : Width37Checked c a s w m) (ok : PrivOK c) (neg : weightedUpper c < 0)
    (check : checkFront37 c a s n start num m u = true) (size : supportSize G = n)
    (lo : start ≤ exc (J G)) (hi : exc (J G) < start + 2*(num:Int))
    (even : (exc (J G)-start)%2 = 0)
    (low : w ≤ widthFloor37 a.top ∨ w ≤ Selection.width G)
    (top : m = 0 ∨ Selection.width G ≤ u) : False := by
  simp only [checkFront37,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at check
  obtain ⟨⟨H,lim,zero,noE,noU⟩,check⟩ := check
  have room : 67 ≤ a.lim + c.H + supportSize G := by omega
  have q := check ((exc (J G)-start)/2).toNat (by omega)
  rw [show start+2*(((exc (J G)-start)/2).toNat : Int) = exc (J G) by omega] at q
  have v := q (debt G-exc (J G)-8).toNat (by omega)
  rw [show exc (J G)+8+((debt G-exc (J G)-8).toNat : Int) = debt G by omega] at v
  obtain ⟨up,ceiling,lower,cert⟩ := v
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have h := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment f.free f.cap stop f.bad (by omega) f.floor f.individual
    ceiling l.nine l.ten ret
  have width : w ≤ Selection.width G := by
    have := Across.width37_paid f.free f.cap stop eq paid
    omega
  have cost := Across.zero_bound (c := c) (r := r) f.free f.cap (eq.trans H.symm) a room zero
  have pure := sum_pureWidth37 f.free f.cap tables floor f.individual
    (n := 30-a.lim) (.inl (by omega)) (by omega) L
    (Selection32.validReduced12 l.nine l.ten) (eq.trans H.symm) a up db width
  refine exclude (width37_price f.free f.cap stop done (eq.trans H.symm) noE room L h b ok
    cost pure ?_) neg paid
  have bound : (m : Int) * Selection.width G ≤ (m : Int) * u := by
    rcases top with rfl|upper
    · simp
    exact Int.mul_le_mul_of_nonneg_left upper (Int.natCast_nonneg m)
  unfold livePrice
  rw [size,noU,Int.zero_mul]
  omega

end Erdos151.Order67.Master
