import order67_lean.master.WidthDebt37
import order67_lean.master.Fee37

/-! For a fixed excess, the width and excess have the same residue
modulo four. Round the fee bound up to that residue before applying the
debt price. The finite check needs only the excess and the active debt. -/
namespace Erdos151.Order67.Master.Spend37
open Reduction Exterior41 Lower33 LowerPrices
variable {G : Host} {e d w : Int}

def minWidth (e : Int) : Int :=
  if e = 24 then 1336 else
  if e = 26 then 1330 else
  if e = 28 then 1328 else
  if e = 30 then 1330 else
  if e = 32 then 1332 else
  if e = 34 then 1326 else
  if e = 36 then 1328 else
  if e = 38 then 1326 else
  if e = 40 then 1308 else
  if e = 42 then 1302 else
  if e = 44 then 1300 else
  if e = 46 then 1302 else
  if e = 48 then 1300 else
  if e = 50 then 1298 else
  if e = 52 then 1292 else
  0

private def rounded (e d : Int) : Int := (29858 + 7*e - loss32 e d - 22*e + 87)/88

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
private theorem scan : (List.range 18).all (fun i =>
    let e := 18 + 2*(i:Int)
    (List.range 58).all fun d =>
      decide (e ≤ d → 57*(e+4*rounded e d) + 145*(d:Int) ≤ 83200 → minWidth e ≤ e + 4*rounded e d)) =
    true := by decide +kernel

private theorem floor_of_grid (initial : 18 ≤ e) (even : e%2 = 0)
    (hi : e ≤ 52) (lo : e ≤ d) (top : d ≤ 57) (residue : (w-e)%4 = 0)
    (fee : 29858 + 7*e - loss32 e d ≤ 22*w) (price : 57*w + 145*d ≤ 83200) :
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
  limit : d ≤ 57
  residue : (w-e)%4 = 0
  floor : minWidth e ≤ w
  price : 57*w + 145*d ≤ 83200

theorem viable37 (l : Lower) (f : Facts G) (stop : NoSigning G) (done : Complete G)
    (h : Reduction.highCount G = 37) (p : Exterior G) (hi : exc (J G) ≤ 52) (ub : debt G ≤ 57) :
    Viable (exc (J G)) (debt G) (Selection.width G) := by
  have residue : (Selection.width G - exc (J G)) % 4 = 0 := by
    have := ambient_width G
    have := p.noCross
    have := p.size
    have := marked_cut_size f.free stop (by omega)
    have := twice_edges G
    have := twice_edges (marked G)
    omega
  have fee := fee_floor37 l f stop p.size p.pure p.noCross (by omega)
  have price := Sloped.width_debt37 f stop done h p
  have lb := internal_le_debt f.free f.cap
  exact ⟨f.bottom,hi,f.even,lb,ub,residue,floor_of_grid f.bottom f.even hi lb ub residue fee price,price⟩

end Erdos151.Order67.Master.Spend37
