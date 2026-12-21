import order67_lean.master.WidthDebt36
import order67_lean.master.Fee36

/-! For a fixed excess, the width and excess have the same residue
modulo four. Round the fee bound up to that residue before applying the
debt price. The finite check needs only the excess and the active debt. -/
namespace Erdos151.Order67.Master.Spend36
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {e d w : Int}

def minWidth (e : Int) : Int :=
  if e = 18 then 1338 else
  if e = 20 then 1336 else
  if e = 22 then 1338 else
  if e = 24 then 1340 else
  if e = 26 then 1334 else
  if e = 28 then 1336 else
  if e = 30 then 1334 else
  if e = 32 then 1336 else
  if e = 34 then 1338 else
  if e = 36 then 1336 else
  if e = 38 then 1330 else
  if e = 40 then 1308 else
  if e = 42 then 1310 else
  if e = 44 then 1304 else
  if e = 46 then 1306 else
  if e = 48 then 1300 else
  if e = 50 then 1298 else 1288

private def rounded (e d : Int) : Int := (29870 + 7*e - loss32 e d - 22*e + 87)/88

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem scan : (List.range 18).all (fun i =>
    let e := 18 + 2*(i:Int)
    (List.range 161).all fun d =>
      decide (e ≤ d → 196*rounded e d + 170*(d:Int) ≤ 70902 → minWidth e ≤ e + 4*rounded e d)) =
    true := by decide +kernel

private theorem floor_of_grid (initial : 18 ≤ e) (even : e%2 = 0)
    (hi : e ≤ 52) (lo : e ≤ d) (top : d ≤ 160) (residue : (w-e)%4 = 0)
    (fee : 29870 + 7*e - loss32 e d ≤ 22*w) (price : 49*(w-e) + 170*d ≤ 70902) :
    minWidth e ≤ w := by
  have test := of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp scan ((e-18)/2).toNat (List.mem_range.mpr (by omega)))
    d.toNat (List.mem_range.mpr (by omega)))
  rw [show 18 + 2*(((e-18)/2).toNat:Int) = e by omega,show (d.toNat:Int) = d by omega] at test
  have cut : 4*rounded e d ≤ w-e := by unfold rounded; omega
  have := test lo (by omega)
  omega

structure Viable (e d w : Int) : Prop where
  low : 18 ≤ e
  top : e ≤ 52
  even : e%2 = 0
  debt : e ≤ d
  limit : d ≤ 160
  residue : (w-e)%4 = 0
  floor : minWidth e ≤ w
  price : 49*(w-e) + 170*d ≤ 70902

theorem viable36 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 36) (p : Exterior G) (hi : exc (J G) ≤ 52) :
    Viable (exc (J G)) (debt G) (Selection.width G) := by
  have residue : (Selection.width G - exc (J G)) % 4 = 0 := by
    have := ambient_width G
    have := p.noCross
    have := p.size
    have := marked_cut_size f.free stop (by omega)
    have := twice_edges G
    have := twice_edges (marked G)
    omega
  have fee := fee_floor36 l f stop p.size p.pure p.noCross (by omega)
  have price := Sloped.width_debt36 f stop done h p
  have lb := internal_le_debt f.free f.cap
  have ub : debt G ≤ 160 := by
    have := debt_upper G
    rw [p.size] at this
    omega
  exact ⟨f.bottom,hi,f.even,lb,ub,residue,floor_of_grid f.bottom f.even hi lb ub residue fee price,price⟩

end Erdos151.Order67.Master.Spend36
