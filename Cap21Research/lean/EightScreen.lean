import EightBound

/-! The finite upper bounds exclude a simultaneous integer assignment.
    The proof uses the full first copy only when its score reaches 13. -/
namespace Erdos151.Cap21.Limit.EightScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Role PairedDual LiveCell

variable {c : Caps} {z : CutRow} {L : Profile} {D : ℤ} {U : Entries} {sharp : Bool}

def Plan.ready (p : Plan) :=
  p.l.d0 = 0 ∧ p.l.d1 = 0 ∧ (p.prices false).required ≤ p.b.paid

instance (p : Plan) : Decidable p.ready := by unfold Plan.ready; infer_instance

/-- Numerator of the disjoint union. Neither part is required to be integral. -/
def combined (L : Profile) (U : Entries) := (supportMass L U).1 + eightMass L U

def Plan.limit (p : Plan) := P.total p.l 94 35 - p.target - p.credit + 1

def Plan.raise (p : Plan) : HostRule :=
  {p.rule 0 0 with bonus := fun m => (p.rule 0 0).bonus m + p.limit}

theorem Plan.funding (p : Plan) (r : p.ready)
    (profile : jointFirst branch flags 177 D L U sharp)
    (enough : D*p.limit ≤ p.rate*combined L U) : hostPaid 177 D L U p.offer p.raise := by
  have step := forkFunding p.offer (p.prices sharp) profile.1 r.2.2
  rw [p.zero_rule] at step
  have scale (V : Entries) (f : CutRow → ℤ → Label → ℤ) :
      tally L V (fun x d u => p.rate * f x d u) = p.rate * tally L V f := by
    induction V with
    | nil => simp [tally]
    | cons u us ih =>
      simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
      rw [ih]
      cases e : (stayRows L)[u.1.index]? <;> simp; ring
  change D*p.limit ≤ p.rate*(tally L U Fork.fringe + tally L U Eight.indicator) at enough
  unfold hostPaid at step ⊢
  simp only [Plan.raise,Plan.rule,Eight.adjust,Fringe.adjust,tally_add,scale,
    Nat.cast_zero,mul_zero,add_zero]
  linear_combination step + enough

/- If the scaled count paid for one unit beyond the column budget,
    the weighted lower and upper bounds would contradict one another. -/
set_option maxHeartbeats 2400000 in
theorem Certified.bound (cert : Certified c) (r : c.p.ready)
    (use : c.p.usable z) (unit : firstUnit D L z)
    (profile : jointFirst branch flags 177 D L U sharp) :
    c.p.rate*combined L U < D*c.p.limit := by
  let p := c.p
  by_contra! enough
  have live : jointLive 177 D L U := profile.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  suffices p.target + p.limit + p.credit ≤ P.total p.l 94 35 by
    unfold Plan.limit at this
    omega
  change P.target p.offer.b 94 35 (-20) + (p.rule 0 0).bonus P + _ + _ ≤ _
  rw [add_assoc (P.target _ _ _ _) _ p.limit]
  refine hostLower live p.offer p.raise p.l (p.funding r profile enough)
    (cert.pair (h:=0) (t:=0) r.2.1) p.credit ?_
  have le : D*(p.credit:ℤ) ≤ ws (withTags L (tags U)) (fun y => (p.credit:ℤ)*firstWeight z y) := by
    rw [Seven.ws_mul,At178.hostSum_eq L (tags U) (f := firstWeight z)
      (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,firstWeight]),mul_comm D]
    exact mul_le_mul_of_nonneg_left unit.1 (Int.natCast_nonneg _)
  refine le_trans (add_le_add le_rfl le) ?_
  rw [← At178.ws_plus]
  refine le_trans ?_ (le_of_eq (add_zero _))
  conv_rhs => rhs; rw [← p.cancel L U]
  rw [← At178.ws_plus]
  apply Seven.ws_mono
  intro u hu
  have mem (gr : u.2.graph) : u ∈ L := by
    have off (i) : u ∉ terminalSide L (tags U) i := by
      intro bad
      simp only [terminalSide,List.mem_append,List.mem_map] at bad
      rcases bad with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp [Sample.graph] at gr
    simp only [withTags,List.mem_append,off,or_false] at hu
    exact (List.mem_filter.mp hu).1
  refine cert.row (h:=0) (t:=0) r.1 use u.2
    (of_decide_eq_true (List.all_eq_true.mp live.1.1.1.2.1.2.1 u hu)) ?_ ?_
  · intro on
    have gr : u.2.graph := by
      rcases on with a|a|a <;> simp [Sample.graph,a]
    exact of_decide_eq_true (List.all_eq_true.mp unit.2 u (mem gr)) on
  · intro off
    have gr : u.2.graph := by simp [Sample.graph,off]
    exact ((of_decide_eq_true (List.all_eq_true.mp live.1.1.1.1 u (mem gr))).2.2 off).2

set_option maxRecDepth 65536 in
theorem interval_bound (a : Certified c0) (b : Certified c1) (e : Certified c2) (f : Certified c3)
    (profile : jointFirst branch flags 177 D L U sharp) (unit : firstUnit D L z) :
    initial z - 26 = 13 ∧ 457*D < 12*combined L U ∧ 3*combined L U < 116*D := by
  have live : jointLive 177 D L U := profile.1.1.1.1.1.1.1.1.1.1.1.1.1.1
  have pos := live.1.1.1.2.1.1
  obtain ⟨y,hy,pre,hz,_,_⟩ := first_present pos unit
  have v : P.valid z ∧ z.live = true := by
    have gr : y.2.graph := by simp [Sample.graph,pre]
    have mem : y ∈ withTags L (tags U) := by simp [withTags,hy,gr]
    have good := of_decide_eq_true (List.all_eq_true.mp live.1.1.1.2.1.2.1 y mem)
    rw [← hz]
    exact ⟨(good.1 gr).1,(good.1 gr).2.trans (decide_eq_true (Or.inr (Or.inl pre)))⟩
  have mx : initial z - 26 ≤ 13 := by
    have md : z.m+z.b ≤ 21 := v.1.2.1
    have qm := v.1.2.2.2.1
    simp [initial,CutRow.excess,v.2]
    omega
  by_cases top : initial z - 26 ≤ 12
  · have low := a.bound (by decide +kernel) ⟨top,Or.inl rfl⟩ unit profile
    have high := b.bound (by decide +kernel) ⟨top,Or.inl rfl⟩ unit profile
    change (-730714564)*combined L U < D*(870942417018 - 899389970605 + 1) at low
    change 1411659016*combined L U < D*(975636870836 - 922085238663 + 1) at high
    omega
  · have hi : 13 ≤ initial z - 26 := by omega
    have low := e.bound (by decide +kernel) ⟨mx,Or.inr hi⟩ unit profile
    have high := f.bound (by decide +kernel) ⟨mx,Or.inr hi⟩ unit profile
    change (-2077017400)*combined L U < D*(2545298912235 - 2588460262299 - 35943867801 + 1) at low
    change 3286278825*combined L U < D*(2110128204825 - 1956701088486 - 26477887975 + 1) at high
    omega

theorem exclusion (a : Certified c0) (b : Certified c1) (e : Certified c2) (f : Certified c3)
    (sharp : Bool) (h t : ℕ) (D : ℤ) (L : Profile) (U : Entries) :
    ¬ jointEight branch flags h t 177 D L U sharp := by
  intro profile
  have pos := profile.live.1.1.1.2.1.1
  obtain ⟨z,unit⟩ := (firstTest_iff pos).mp profile.1.1.2
  obtain ⟨_,lb,ub⟩ := interval_bound a b e f profile.1.1 unit
  have eq : combined L U = D*((h:ℤ)+t) := by
    rw [combined,profile.1.2,profile.2,mul_add]
  have low : 38*D < combined L U := by omega
  have high : combined L U < 39*D := by omega
  rw [eq,mul_comm 38] at low
  rw [eq,mul_comm 39] at high
  have below := lt_of_mul_lt_mul_left low pos.le
  have above := lt_of_mul_lt_mul_left high pos.le
  omega

#print axioms Plan.funding
#print axioms Certified.bound
#print axioms interval_bound
#print axioms exclusion
end Erdos151.Cap21.Limit.EightScreen
