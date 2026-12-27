import MaxBound

import PositiveScreen

/-! One certified plan gives an affine bound applicable to any branch
    and either incidence mode. Its free rates price the two observed
    integer survivor counts. -/
namespace Erdos151.Cap21.Limit.MaxScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Role PairedDual LiveCell

variable {c : Caps} {z : CutRow} {L : Profile} {D : ℤ} {U : Entries} {sharp : Bool}

def Plan.ready (p : Plan) :=
  p.l.d0 = 0 ∧ p.l.d1 = 0 ∧ (p.prices false).required ≤ p.b.paid

instance (p : Plan) : Decidable p.ready := by unfold Plan.ready; infer_instance


variable {h a X : ℕ}

variable {b : Layers.Branch} {f : Fork.Support}

def Plan.light (p : Plan) : ℤ :=
  -24*(p.light12:ℤ) - 26*p.light13 + 10*p.shared + 8*p.exterior

def Plan.broad (p : Plan) : ℤ :=
  10*(p.layer:ℤ) - 24*p.broad12 - 26*p.broad13 - 8*p.trigger12 - 10*p.trigger13 + 8*p.outside

def Plan.adjusted (p : Plan) (b : Layers.Branch) (h a X : ℕ) : HostRule :=
  {p.rule 0 0 with
    bonus := fun v => (p.rule 0 0).bonus v + p.light*b.light + p.broad*b.broad +
      p.rate*((h:ℤ)+a) + p.fringe*h + (p.bare:ℤ)*X}

set_option maxHeartbeats 5000000 in
theorem Plan.reduce (p : Plan) (hf : p.high = 0 ∨ f.high = true) :
    p.full b f h a X = p.adjusted b h a X := by
  unfold Plan.adjusted
  have bonus : (p.full b f h a X).bonus = fun v => (p.rule 0 0).bonus v + p.light*b.light +
      p.broad*b.broad + p.rate*((h:ℤ)+a) + p.fringe*h + (p.bare:ℤ)*X := by
    funext v
    simp only [Plan.light,Plan.broad,Plan.full,Plan.rule,Bare.rule,Bare.adjust,Eight.adjust,
      Fringe.adjust,Plan.prices,Fork.Prices.rule,Fork.Prices.combine,Shared.Prices.combine,
      Layers.Prices.combine,Fork.targets,Shared.targets,Layers.targets,Fork.target,Shared.target,
      Layers.target,Layers.coeff,Layers.Branch.count,List.map_cons,List.map_nil,List.sum_cons,
      List.sum_nil,Bool.false_eq_true,if_false,if_true]
    rcases hf with h|h <;> simp [h,Fork.minimum] <;> ring
  have overflow : (p.full b f h a X).overflow = (p.rule 0 0).overflow := by
    funext e
    simp only [Plan.full,Plan.rule,Bare.rule,Bare.adjust,Eight.adjust,Fringe.adjust,Plan.prices,
      Fork.Prices.rule,Fork.Prices.combine,Shared.Prices.combine,Layers.Prices.combine,Fork.overflows,Fork.overflow,List.map_cons,
      List.map_nil,List.sum_cons,List.sum_nil]
    rcases hf with h|h <;> simp [h]
  dsimp only
  rw [← bonus,← overflow]
  rfl

theorem Plan.funding (p : Plan) (r : p.ready)
    (hf : p.high = 0 ∨ f.high = true)
    (profile : jointBare b f h a X 177 D L U sharp) :
    hostPaid 177 D L U p.offer (p.adjusted b h a X) := by
  have step := bareFunding p.offer (p.prices sharp) (p.rate+p.fringe) p.rate p.bare profile r.2.2
  unfold Bare.rule at step
  rw [p.zero_rule] at step
  rw [← p.reduce hf]
  exact step

set_option maxHeartbeats 2400000 in
theorem Certified.bound (cert : Certified c) (r : c.p.ready)
    (hf : c.p.high = 0 ∨ f.high = true)
    (use : c.p.usable z) (unit : firstUnit D L z)
    (profile : jointBare b f h a X 177 D L U sharp) :
    c.p.target + c.p.light*b.light + c.p.broad*b.broad + c.p.rate*((h:ℤ)+a) +
      c.p.fringe*h + (c.p.bare:ℤ)*X + c.p.credit ≤ P.total c.p.l 94 35 := by
  let p := c.p
  have live := profile.1.live
  have eq : p.target + p.light*b.light + p.broad*b.broad + p.rate*((h:ℤ)+a) +
      p.fringe*h + (p.bare:ℤ)*X =
      P.target p.offer.b 94 35 (-20) + (p.adjusted b h a X).bonus P := by
    simp only [Plan.target,Plan.adjusted]
    change _ = P.target p.b 94 35 (-20) + _
    ring
  rw [eq]
  refine hostLower live p.offer (p.adjusted b h a X) p.l (p.funding r hf profile)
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


theorem firstScore (profile : jointBare b f h a X 177 D L U sharp) :
    ∃ z, firstUnit D L z ∧ -20 ≤ initial z - 26 ∧ initial z - 26 ≤ (if f.high then 13 else 11) := by
  obtain ⟨u,w⟩ := f
  cases w
  · exact PositiveScreen.firstScore profile
  have live := profile.1.live
  have pos := live.1.1.1.2.1.1
  obtain ⟨z,unit⟩ := (firstTest_iff pos).mp profile.1.1.1.2
  obtain ⟨y,hy,pre,hz,he,hB⟩ := first_present pos unit
  have gr : y.2.graph := by simp [Sample.graph,pre]
  have mem : y ∈ withTags L (tags U) := by simp [withTags,hy,gr]
  have good := of_decide_eq_true (List.all_eq_true.mp live.1.1.1.2.1.2.1 y mem)
  have lo := good.2.2.1 pre
  rw [he,hB] at lo
  refine ⟨z,unit,lo,?_⟩
  have v : P.valid z ∧ z.live = true := by
    rw [← hz]
    exact ⟨(good.1 gr).1,(good.1 gr).2.trans (decide_eq_true (Or.inr (Or.inl pre)))⟩
  have md : z.m+z.b ≤ 21 := v.1.2.1
  have qm := v.1.2.2.2.1
  simp [initial,CutRow.excess,v.2]
  omega

theorem minimumRate (profile : jointBare b f h a X 177 D L U sharp) (r : ℤ)
    (sign : 0 ≤ r ∨ f.fringe = false) : r*Fringe.floor b f ≤ r*h := by
  have lo := profile.1.1.lower
  rcases sign with pos|off
  · exact mul_le_mul_of_nonneg_left (by exact_mod_cast lo) pos
  have zero := profile.1.1.1.1.2.1.1
  simp only [Fork.passes,off,Bool.false_eq_true,if_false,profile.1.1.2] at zero
  have pos := profile.1.live.1.1.1.2.1.1
  have eq : Fringe.floor b f = h := by
    have := (mul_eq_zero.mp zero).resolve_left (ne_of_gt pos)
    omega
  rw [eq]

#print axioms Plan.reduce
#print axioms Plan.funding
#print axioms Certified.bound
#print axioms firstScore
#print axioms minimumRate
end Erdos151.Cap21.Limit.MaxScreen
