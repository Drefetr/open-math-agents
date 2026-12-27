import PositiveBound

import ForkDiagnostics177

/-! One full first deletion carries the score credit. Nonnegative bare
    fees give the same strict separation for every X at least one. -/
namespace Erdos151.Cap21.Limit.PositiveScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Role PairedDual LiveCell

variable {c : Caps} {z : CutRow} {L : Profile} {D : ℤ} {U : Entries} {sharp : Bool}

def Plan.ready (p : Plan) :=
  p.l.d0 = 0 ∧ p.l.d1 = 0 ∧ (p.prices false).required ≤ p.b.paid

instance (p : Plan) : Decidable p.ready := by unfold Plan.ready; infer_instance


variable {h a X : ℕ}

/-- Include the observed counts only in the constant term. -/
def Plan.full (p : Plan) (h a X : ℕ) : HostRule :=
  Bare.rule (p.prices false) p.branch p.flags P (-20) h a X p.rate p.rate p.bare

theorem Plan.funding (p : Plan) (r : p.ready)
    (profile : jointBare p.branch p.flags h a X 177 D L U sharp) :
    hostPaid 177 D L U p.offer (p.full h a X) := by
  have step := bareFunding p.offer (p.prices sharp) p.rate p.rate p.bare profile r.2.2
  unfold Bare.rule at step
  rw [p.zero_rule] at step
  exact step

set_option maxHeartbeats 2400000 in
theorem Certified.bound (cert : Certified c) (r : c.p.ready)
    (use : c.p.usable z) (unit : firstUnit D L z)
    (profile : jointBare c.p.branch c.p.flags h a X 177 D L U sharp) :
    c.p.target + c.p.rate * ((h:ℤ)+a) + (c.p.bare:ℤ)*X + c.p.credit ≤
      P.total c.p.l 94 35 := by
  let p := c.p
  have live := profile.1.live
  have eq : p.target + p.rate * ((h:ℤ)+a) + (p.bare:ℤ)*X =
      P.target p.offer.b 94 35 (-20) + (p.full h a X).bonus P := by
    simp only [Plan.target,Plan.full,Plan.rule,Bare.rule,Bare.adjust,Eight.adjust,
      Fringe.adjust,Nat.cast_zero, mul_zero, add_zero]
    change _ = P.target p.b 94 35 (-20) + _
    ring
  rw [eq]
  refine hostLower live p.offer (p.full h a X) p.l (p.funding r profile)
    (cert.pair (h:=h) (t:=a) r.2.1) p.credit ?_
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
  refine cert.row (h:=h) (t:=a) r.1 use u.2
    (of_decide_eq_true (List.all_eq_true.mp live.1.1.1.2.1.2.1 u hu)) ?_ ?_
  · intro on
    have gr : u.2.graph := by
      rcases on with a|a|a <;> simp [Sample.graph,a]
    exact of_decide_eq_true (List.all_eq_true.mp unit.2 u (mem gr)) on
  · intro off
    have gr : u.2.graph := by simp [Sample.graph,off]
    exact ((of_decide_eq_true (List.all_eq_true.mp live.1.1.1.1 u (mem gr))).2.2 off).2


def Plan.gap (p : Plan) (size : ℕ) :=
  p.ready ∧ P.total p.l 94 35 < p.target + p.rate*size + p.bare + p.credit

instance (p : Plan) (size : ℕ) : Decidable (p.gap size) := by unfold Plan.gap; infer_instance

theorem Certified.exclude (cert : Certified c) {size : ℕ} (r : c.p.gap size)
    (use : c.p.usable z) (unit : firstUnit D L z)
    (profile : jointBare c.p.branch c.p.flags h a X 177 D L U sharp)
    (pos : 0 < X) (price : c.p.rate*size ≤ c.p.rate*((h:ℤ)+a)) : False := by
  have upper := cert.bound r.1 use unit profile
  have fee : (c.p.bare:ℤ) ≤ (c.p.bare:ℤ)*X := by
    simpa using mul_le_mul_of_nonneg_left (show (1:ℤ) ≤ X by omega) (Int.natCast_nonneg c.p.bare)
  have lower := r.2
  omega

theorem firstScore {b : Layers.Branch} {f : Bool}
    (profile : jointBare b ⟨f,false⟩ h a X 177 D L U sharp) :
    ∃ z, firstUnit D L z ∧ -20 ≤ initial z - 26 ∧ initial z - 26 ≤ 11 := by
  have live := profile.1.live
  have pos := live.1.1.1.2.1.1
  obtain ⟨z,unit⟩ := (firstTest_iff pos).mp profile.1.1.1.2
  obtain ⟨y,hy,pre,hz,he,hB⟩ := first_present pos unit
  have gr : y.2.graph := by simp [Sample.graph,pre]
  have mem : y ∈ withTags L (tags U) := by simp [withTags,hy,gr]
  have good := of_decide_eq_true (List.all_eq_true.mp live.1.1.1.2.1.2.1 y mem)
  have hi := initial_ceiling live.1.1.1 (U:=U) profile.1.1.1.1.2.1.2 hy (Or.inr (Or.inl pre))
  rw [hz] at hi
  have lo := good.2.2.1 pre
  rw [he,hB] at lo
  exact ⟨z,unit,lo,by omega⟩

#print axioms Plan.funding
#print axioms Certified.bound
#print axioms Certified.exclude
#print axioms firstScore
end Erdos151.Cap21.Limit.PositiveScreen
