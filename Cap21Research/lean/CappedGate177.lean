import CappedLower177
import PairCredit178
import PairedBridge
import Intrinsic20
import Lift

/-! Graph exclusion from paired certificates. All sums use the same
    deletion sequence and the same two terminal graphs. -/
namespace Erdos151.Cap21.Capped
open Erdos151.Cap19 (Bounds)
open Erdos151.Cap21.Paired (Direction funding child problem)
open Erdos151.Adaptive
open Finset Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open scoped Classical
noncomputable section
open Erdos151.GeneralAllowance

variable {n : ℕ}
open Erdos151.Cap18 in
theorem comparison177 (f : ℕ) : ComparisonEdgeFloor (N := n) 21 177 f := by
  apply strict_floor (child := flo20) (by decide) floor20
  have check : ((List.range 22).all fun d =>
      decide (177*(d:ℤ)+125 ≤ 2*((d:ℤ)*d + flo20 (177-d-1)))) = true := by decide +kernel
  intro d hd
  have := of_decide_eq_true (List.all_eq_true.mp check d (List.mem_range.mpr (by omega)))
  norm_num at *
  omega

theorem no_colourable177 {G : SimpleGraph (Fin 177)} (cap : graphCap G 21)
    (good : Colourable G) : False := by
  obtain ⟨c,hc⟩ := good
  have h : GoodColouring (restrict (markedGraph G) univ) c :=
    ⟨hc.1, fun x y z xy yz zx => hc.2 x y z xy.1 yz.1 zx.1⟩
  let t := untrimmed h
  let F := side t false
  have bad := comparison177 (n := 177) (F.edgeFinset.card+1) univ F
    (by simp) (side_triangleFree t false) (fun {_ _} e => e.2) (side_cap_of t false cap)
  omega


variable {G : SimpleGraph (Fin 177)} {T : Finset (Fin 177)} {z : Fin 177}
  {D : Fin 177 → Finset (Fin 177)} {k : ℕ} {p a U m : ℤ}
  {d : Direction} {l : Bounds}

theorem terminal (s : Series 21 20 16 G T z D univ k p)
    (L : Ledger 21 20 16 G (T.erase z) k p a U) (cap : graphCap G 21) {c}
    (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (fit : Fits d (supportSize G) k m l) :
    -(d.b.paid:ℤ)*(graphWidth G-p-2*a) - d.b.inactive*(loadOn G univ (univ \ activeSet G)-U) ≤
      2*((177-supportSize G:ℕ):ℤ)*l.d0 + 2*((supportSize G-(k+1):ℕ):ℤ)*l.d1 +
      (∑ y ∈ T.erase z ∩ liveSet G univ, d.cost (cutRow G y)) +
      (d.penalty:ℤ)*(Trial.record G T z D
        (fun i => graphDegree (side (untrimmed good) i))).seven.bare := by
  rw [root_live]
  let v := fun i => graphDegree (side (untrimmed good) i)
  have line (tag : Bool) (j : ℕ) :
      (problem 177).line d.b.toBid k tag j = d.b.line (k+2) tag j := by
    simp only [PriceCheck.Model.line,problem,PriceCheck.Paired.model,Bid.line,Z,
      show 179-1-(k+2) = 177-1-k by omega]
  have idle := fit.idle
  have pair := fit.pair
  simp only [← line] at idle pair
  have step := PriceCheck.Paired.terminalBy (d:=d.offer) (l:=l) (child 177) s L cap good idle
    (fun y => (d.penalty:ℤ)*Trial.bareGap (cutRow G y) ((v false y:ℤ)+v true y))
    (fun y _ on hi hj w => pair _ on _ _ hi hj w)
  rw [← mul_sum] at step
  simp only [Trial.seven,Trial.sevenTotals,Trial.tagged_record]
  exact step

set_option maxHeartbeats 1200000 in
theorem upper (s : Series 21 20 16 G T z D univ k p)
    (L : Ledger 21 20 16 G (T.erase z) k p a U) (h4 : G.CliqueFree 4) (cap : graphCap G 21)
    {c} (good : GoodColouring (restrict (markedGraph G) (T.erase z)) c)
    (seven : (Trial.record G T z D (fun i => graphDegree (side (untrimmed good) i))).seven.Fits)
    (fit : Fits d (supportSize G) k m l)
    (pre : ∀ x ∈ univ \ T, m ≤ peakAt 21 G D x) (last : peakAt 21 G D z ≤ m) :
    (∑ y, charge G T z D d.b m y) +
      (-(d.b.paid:ℤ)*(graphWidth G-p-2*a) -
        d.b.inactive*(loadOn G univ (univ \ activeSet G)-U)) ≤
    total l (supportSize G) k + (d.b.paid:ℤ)*(2*a) +
      (d.b.crossing:ℤ)*(∑ y ∈ univ \ T.erase z, (2*into (bare G) (D y) y -
        into (bare G) univ y - into (bare G) (univ \ liveSet G univ) y)) := by
  have rows := charge_bound (b:=d.b) (l:=l) (m:=m) s h4 cap d.cost d.fee
    fit.off fit.stay fit.pre fit.last pre last
  have terms := terminal s L cap good fit
  have budget := funding s L good seven fit.funded
  unfold total
  omega

def model177 : Erdos151.PriceCheck.Model := problem 177

theorem no_cap21_of_covered (cover : Covered) (h4 : G.CliqueFree 4) (cap : graphCap G 21) :
    False := by
  have sz : OrderFloor G 20 := fun _ w => (intrinsic20 h4 w).1
  have fl : ∀ Q, Witness G Q → 16 ≤ exc Q := fun _ w => (intrinsic20 h4 w).2
  obtain ⟨k,F,p,a,U,L,size⟩ := Trial.route (M:=model177) (by decide) (by decide) (by decide)
    h4 cap sz fl (no_colourable177 cap)
  have test : Trial.SolvesSeven model177
      (fun t s k m => t.seven.Fits ∧ ∃ d l, Fits d s k m l) :=
    fun _ _ sk sn _ _ seven m lo hi => ⟨seven,cover _ _ sk sn m lo hi⟩
  refine Trial.reduceSeven (M:=model177) (H:=G) h4 test L size ?_
  intro T z D eq s c good answers
  subst F
  obtain ⟨m,bot,top,low,pre,last,many⟩ := s.peak179 h4 cap
  obtain ⟨seven,d,l,fit⟩ := answers _ bot top
  have bound := (lower s L h4 cap low many d.b).trans (upper s L h4 cap good seven fit pre last)
  exact (not_lt_of_ge (le_of_add_le_add_right (le_of_add_le_add_right bound))) fit.strict

#print axioms comparison177
#print axioms no_colourable177
#print axioms terminal
#print axioms upper
#print axioms no_cap21_of_covered
end
end Erdos151.Cap21.Capped
