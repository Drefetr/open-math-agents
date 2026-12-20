import order67_lean.master.PureTrial
import order67_lean.master.PureDebt34
import order67_lean.master.DebtSlope34
import order67_lean.master.Tight34
import order67_lean.master.CutExclude

/-! Tighten the trial domain without using its membership or soundness. -/
namespace Erdos151.Order67.Master
open Reduction Exterior41 LowerPrices Lower33
variable {G : Host}

theorem bounded34 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34) (fl : WitnessCore.OrderFloor G 28) :
    exc (J G) ≤ 24 ∧ debt G ≤ 37 := by
  rcases tight34 f stop done h a.paths fl l.nine l.ten with ok|⟨lo,hi,gap,dh⟩
  · exact ok
  exact False.elim (exclude_cut26 f l a.paths stop done h fl lo hi gap dh)

structure Trial34 (G : Host) : Prop where
  zero : crossing G = 0
  size : supportSize G = 33
  point : cell G ∈ Prices34.points
  band : Spend34.Sloped.remaining (exc (J G)) (Selection.width G)
  low : exc (J G) ≤ debt G
  high : debt G ≤ 20
  start : Selection.width G = 1366 → debt G ≤ 19
  mass : Selection.width G + 2*debt G ≤ 1206 + exc (J G) + 2*(pureX G : Int)
  excess : 26 * (pureX G : Int) + 17 * debt G ≤ 2856
  balance : 29 * (Selection.width G - exc (J G)) + 96 * debt G ≤ 41346

theorem trial34 (a : Local) (l : Lower) (f : Facts G) (stop : NoSigning G)
    (done : Complete G) (h : Reduction.highCount G = 34) (hi : exc (J G) ≤ 24)
    (db : debt G ≤ 37) (c : crossing G = 0) : Trial34 G := by
  have low := internal_le_debt f.free f.cap
  have dh := Spend34.pureDebt a l f stop done h hi db c
  have e : exc (J G) ≤ 22 := by omega
  have p := Spend34.exterior_of_zero f stop done h c
  obtain ⟨hp,_,_⟩ := pure_trial a l f stop done h c e
  obtain ⟨d,start,win⟩ := Spend34.debt_twenty a l f stop done h c e
  refine ⟨c,p.size,hp,win,low,d,start,?_,?_,Spend34.debt_ceiling a l f stop done h p e⟩
  · have := ambient_width G
    have := marked_cut_size f.free stop (by omega)
    have := mixed_budget f.free f.cap stop (by omega)
    have := debt_identity G
    have := crossing_identity f.free
    have := p.size
    omega
  obtain ⟨r,L,ret,sat⟩ := completedLinks f.free
  have pr := contact_inputs small_census f.free f.cap stop done (L := L) ⟨ret,sat⟩
  unfold Spend34.Sloped.remaining at win
  exact Spend34.excess_debt f stop done h p pr.pure (Spend34.root a l f p e) (by omega)

end Erdos151.Order67.Master
