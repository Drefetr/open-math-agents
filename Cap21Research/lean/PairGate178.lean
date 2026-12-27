import PairLower178
import PairTerminal178
import Intrinsic20
import Lift

/-! Graph exclusion from paired certificates. All sums use the same
    deletion sequence and the same two terminal graphs. -/
namespace Erdos151.Cap21.Paired
open Erdos151.Cap19 (Bounds)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
open Erdos151.GeneralAllowance

variable {n : ℕ}
open Erdos151.Cap18 in
theorem comparison178 (f : ℕ) : ComparisonEdgeFloor (N := n) 21 178 f := by
  apply strict_floor (child := flo20) (by decide) floor20
  have check : ((List.range 22).all fun d =>
      decide (178*(d:ℤ)+158 ≤ 2*((d:ℤ)*d + flo20 (178-d-1)))) = true := by decide +kernel
  intro d hd
  have := of_decide_eq_true (List.all_eq_true.mp check d (List.mem_range.mpr (by omega)))
  norm_num at *
  omega

theorem no_colourable178 {G : SimpleGraph (Fin 178)} (cap : graphCap G 21)
    (good : Colourable G) : False := by
  obtain ⟨c,hc⟩ := good
  have h : GoodColouring (restrict (markedGraph G) univ) c :=
    ⟨hc.1, fun x y z xy yz zx => hc.2 x y z xy.1 yz.1 zx.1⟩
  let t := untrimmed h
  let F := side t false
  have bad := comparison178 (n := 178) (F.edgeFinset.card+1) univ F
    (by simp) (side_triangleFree t false) (fun {_ _} e => e.2) (side_cap_of t false cap)
  omega


variable {G : SimpleGraph (Fin 178)} {T : Finset (Fin 178)} {z : Fin 178}
  {D : Fin 178 → Finset (Fin 178)} {k : ℕ} {p a U m : ℤ}
  {d : Direction} {l : Bounds}

set_option maxHeartbeats 1200000 in
theorem upper (s : Series 21 20 16 G T z D univ k p)
    (L : Ledger 21 20 16 G (T.erase z) k p a U) (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (seven : (Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i))).seven.Fits)
    (fit : Fits d (supportSize G) k m l)
    (pre : ∀ x ∈ univ \ T, m ≤ peakAt 21 G D x) (last : peakAt 21 G D z ≤ m) :
    (∑ y, groupPrice G T z D d.b m y) +
      (-(d.b.paid:ℤ)*(graphWidth G-p-2*a) -
        d.b.inactive*(loadOn G univ (univ \ activeSet G)-U)) ≤
    total l (supportSize G) k + (d.b.paid:ℤ)*(2*a) +
      (d.b.crossing:ℤ)*(∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y -
        into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y)) := by
  have rows := group_bound_adjusted (b:=d.b) (l:=l) (m:=m) s h4 cap d.cost d.fee
    fit.off fit.stay fit.pre fit.last pre last
  have terms := terminal s L cap good fit
  have budget := funding s L good seven fit.funded
  unfold total
  omega

def model178 : Erdos151.PriceCheck.Model := {model179 with n := 178}

theorem no_cap21_of_covered (cover : Covered) (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    False := by
  have sz : OrderFloor G 20 := fun _ w => (intrinsic20 h4 w).1
  have fl : ∀ Q, Witness G Q → 16 ≤ exc Q := fun _ w => (intrinsic20 h4 w).2
  obtain ⟨k,F,p,a,U,L,size⟩ := Trial.route (M:=model178) (by decide) (by decide) (by decide)
    h4 cap sz fl (no_colourable178 cap)
  have test : Trial.SolvesSeven model178
      (fun t s k m => t.seven.Fits ∧ ∃ d l, Fits d s k m l) :=
    fun _ _ sk sn _ _ seven m lo hi => ⟨seven,cover _ _ sk sn m lo hi⟩
  refine Trial.reduceSeven (M:=model178) (H:=G) h4 test L size ?_
  intro T z D eq s c good answers
  subst F
  obtain ⟨m,bot,top,low,pre,last,many⟩ := s.peak179 h4 cap
  obtain ⟨seven,d,l,fit⟩ := answers _ bot top
  have bound := (lower s L h4 cap low many d.b).trans (upper s L h4 cap good seven fit pre last)
  exact (not_lt_of_ge (le_of_add_le_add_right (le_of_add_le_add_right bound))) fit.strict

#print axioms comparison178
#print axioms no_colourable178
#print axioms upper
#print axioms no_cap21_of_covered
end
end Erdos151.Cap21.Paired
