import order67_lean.master.Rows38
import order67_lean.master.Paid38
import order67_lean.master.PeelTuran38

/-! Charge a width interval and a lower bound on the number of exposed
vertices. At three or six exposed vertices the Turán inequality
forces either a larger cut or a larger number of exposed vertices. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host}

open private exposed_split38 from order67_lean.master.ExposedPair38

private def needed38 (n : Nat) (t q : Int) : Int :=
  if n = 6 then (if q < 15 then 9 else 6)
  else if n = 3 then (if t-18 ≤ q then 3 else if q ≤ 8 then 12 else 9)
  else 0

private theorem needed38_le {n z : Nat} {t q : Int}
    (enough : n ≤ z) (lo : 28 ≤ t) (hi : t ≤ 29)
    (bound : 9*(z:Int) + t - 29 ≤ 2*(q + (z:Int)*z/3)) :
    needed38 n t q ≤ (z:Int) := by
  unfold needed38
  by_cases large : 12 ≤ z
  · split_ifs <;> omega
  by_cases small : z < 3
  · split_ifs <;> omega
  have h : z = 3 ∨ z = 4 ∨ z = 5 ∨ z = 6 ∨ z = 7 ∨ z = 8 ∨ z = 9 ∨ z = 10 ∨ z = 11 :=
    by omega
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> split_ifs <;> omega

def band38 (c : Book) (a : AcrossRates) (s : FrontRates)
    (start : Int) (num t0 t1 n : Nat) (w : Int) (m mix : Nat) : Bool :=
  decide (c.H = 38 ∧ a.lim + t0 = 29 ∧ a.hi = 0 ∧ s.ext = 0 ∧ 0 ≤ s.unit ∧ m = s.q * (7 * mix)) &&
  (List.range num).all fun i =>
    let e := start + 2*(i : Int)
    (List.range (54-e).toNat).all fun j =>
      let d := e + 8 + (j : Int)
      decide (e ≤ a.top ∧ e ≤ 88 ∧
        63 * (w - 1) < 83358 + 3 * (398 + 8 * d - loss32 e d)) &&
      (List.range (t1+1-t0)).all fun y =>
        let t : Int := t0+y
        let z := needed38 n t (d-e)
        decide (scale * (3 * loss32 e d) - (c.live * t + c.e * e + c.debt * d) + c.one -
          (acrossCost a c.H t e + s.unit * z - (m : Int) * w) ≤ c.f.cut)

theorem closeBand38 {c : Book} {a : AcrossRates} {s : FrontRates}
    {t0 t1 n : Nat} {start : Int} {num m mix : Nat} {w : Int} (f : Facts G)
    (stop : NoSigning G) (done : Complete G) (eq : Reduction.highCount G = 38)
    (floor : WitnessCore.OrderFloor G 28) (tables : ShortTables) (l : Lower)
    (gap : exc (J G) + 8 ≤ debt G) (db : debt G ≤ 61)
    (b : Width38Checked c a s w m) (ok : PrivOK c) (neg : weightedUpper c < 0)
    (check : band38 c a s start num t0 t1 n w m mix = true)
    (sz : supportSize G = t0 ∨ (t0 = 28 ∧ supportSize G ≤ 29 ∧ 28 ≤ supportSize G ∧
      exc (J G) ≤ 28 ∧ ∀ Q, Witness G Q → 22 ≤ exc Q))
    (hiSize : supportSize G ≤ t1) (cutLo : n ≤ count (exposed G)) (floorSize : 28 ≤ t0)
    (lo : start ≤ exc (J G)) (hi : exc (J G) < start + 2*(num:Int))
    (even : (exc (J G)-start)%2 = 0)
    (counted : mix = 0 ∨ mix + 29 ≤ n + t0) : False := by
  simp only [band38,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    decide_eq_true_eq] at check
  obtain ⟨⟨H,lim,zero,noE,pos,rate⟩,check⟩ := check
  have room : 67 ≤ a.lim + c.H + supportSize G := by omega
  have q := check ((exc (J G)-start)/2).toNat (by omega)
  rw [show start+2*(((exc (J G)-start)/2).toNat : Int) = exc (J G) by omega] at q
  have v := q (debt G-exc (J G)-8).toNat (by omega)
  rw [show exc (J G)+8+((debt G-exc (J G)-8).toNat : Int) = debt G by omega] at v
  obtain ⟨⟨up,ceiling,lower⟩,tests⟩ := v
  have t := tests (supportSize G-t0) (by omega)
  rw [show (t0:Int)+((supportSize G-t0 : Nat) : Int) = supportSize G by omega] at t
  have lim : needed38 n (supportSize G) (debt G - exc (J G)) ≤ (count (exposed G):Int) := by
    apply needed38_le cutLo (by omega) (by omega)
    have := crossing_identity f.free
    have := full_le_debt f.free f.cap
    have := (exposedTuran38 f.free f.cap stop done eq).1
    omega
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have h := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  have paid := force32_payment f.free f.cap stop f.bad (by omega) f.floor f.individual
    ceiling l.nine l.ten ret
  have width : w ≤ Selection.width G := by
    have := Across.width38_paid f.free f.cap stop eq paid
    omega
  have cost := Across.zero_bound (c := c) (r := r) f.free f.cap (eq.trans H.symm) a room zero
  have pure := sum_pureWidth38 f.free f.cap tables floor f.individual
    (n := 29-a.lim) (by
      rcases sz with h|⟨h,b,_,c,d⟩
      · exact .inl (by omega)
      exact .inr ⟨by omega,by omega,c,d⟩) (by omega) L
    (Selection32.validReduced12 l.nine l.ten) (eq.trans H.symm) a up db (Int.le_refl _)
  have number : mix ≤ count (Initial34.mixed G) := by
    have := exposed_split38 f done eq
    omega
  have shift := shift38 G c.H (29-a.lim) a.top mix w number width
  refine exclude (width38_price f.free f.cap stop done (eq.trans H.symm) noE room L h b ok
    cost rate (by omega) ?_) neg paid
  have := Int.mul_le_mul_of_nonneg_left lim pos
  unfold livePrice
  omega

end Erdos151.Order67.Master
