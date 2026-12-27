import PositiveRows

/-! Keep the two idle degree charges on their original host. This is
    a bound on joint profiles, which repeat a single inactive degree. -/
namespace Erdos151.Cap21.Limit.PositiveScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Role PairedDual LiveCell

namespace Plan

def transfer (p : Plan) (y : Sample) : ℤ :=
  if y.role = idle then -2*P.line p.b 35 false y.d
  else if y.role = d0 then P.line p.b 35 false y.d else 0

theorem cancel (p : Plan) (L : Profile) (U : Entries) :
    ws (withTags L (tags U)) p.transfer = 0 := by
  have one (i) : ws (terminalSide L (tags U) i) p.transfer =
      ws L (fun y => if y.role = idle then P.line p.b 35 false y.d else 0) := by
    rw [terminalSide,At178.ws_append]
    have zero : ws ((tags U).map fun a => (a.count,⟨d1,⟨0,0,0,0,false⟩,0,0,a.degree i⟩))
        p.transfer = 0 := by simp [ws,transfer,Function.comp_def]
    rw [zero,add_zero]
    induction L with
    | nil => rfl
    | cons u us ih =>
      by_cases h : u.2.role = idle <;> simp [ws,transfer,h] at ih ⊢ <;> exact ih
  rw [withTags,At178.ws_append,At178.ws_append,one,one]
  clear one
  induction L with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨a,⟨g,x,e,B,d⟩⟩ := u
    cases g <;> simp [ws,Sample.graph,transfer] at ih ⊢ <;> linarith only [ih]

def direction (p : Plan) : HostScalar.Direction := ⟨p.b,p.crossing,p.rule 0 0,0⟩

open scoped Classical in
noncomputable def offer (p : Plan) : Offer :=
  {p.seed with cost := fun x => if P.valid x ∧ p.active x then p.l.stay - p.cap x
    else HostScalar.cost P p.direction 35 (-20) x}

def usable (p : Plan) (z : CutRow) :=
  initial z - 26 ≤ p.ceiling ∧ (p.credit = 0 ∨ p.low ≤ initial z - 26)

theorem zero_rule (p : Plan) (sharp : Bool) :
    (p.prices sharp).rule p.branch p.flags P (-20) = (p.prices false).rule p.branch p.flags P (-20) := by
  simp only [Plan.prices,Fork.Prices.rule,Fork.Prices.combine,Shared.Prices.combine,
    Layers.Prices.combine,Stage.Prices.combine,Nine.Prices.combine,Five.Prices.combine,
    Initial.Prices.combine,Excess.Prices.rule,Excess.Prices.strong,Incidence.Prices.strong,
    TenCut.zero,Fork.Prices.reduced,Shared.Prices.reduced,Layers.Prices.reduced,
    Stage.Prices.reduced,Nine.Prices.reduced,Five.Prices.reduced,Initial.Prices.reduced,
    Initial.Prices.required]

end Plan

variable {c : Caps} {z : CutRow} {h t : ℕ} {L : Profile} {D : ℤ} {U : Entries}

theorem Certified.pair (cert : Certified c) (d1zero : c.p.l.d1 = 0)
    (x : CutRow) (on : x.live = true) (i j : ℕ) (hi : i ≤ 21) (hj : j ≤ 21)
    (width : (i:ℤ)+j ≤ x.width) (u : Label) (ok : Valid 6 x ((i:ℤ)+j) u) :
    P.line c.p.offer.b 35 true i + P.line c.p.offer.b 35 true j +
      (c.p.rule h t).reward c.p.offer x ((i:ℤ)+j) u ≤ 2*c.p.l.d1 + c.p.offer.cost x := by
  classical
  rw [d1zero,mul_zero,zero_add]
  change P.line c.p.b 35 true i + P.line c.p.b 35 true j +
    (c.p.rule 0 0).reward c.p.seed x ((i:ℤ)+j) u ≤
      if P.valid x ∧ c.p.active x then c.p.l.stay - c.p.cap x
      else HostScalar.cost P c.p.direction 35 (-20) x
  split
  · rename_i h
    have le := cert.survivor h.1 on h.2 i j hi hj ok
    unfold Plan.cap
    omega
  · exact HostScalar.cost_bound (p:=P) (m:=(-20)) (k:=35) c.p.direction x hi hj width ok

theorem Certified.row (cert : Certified c) (dz : c.p.l.d0 = 0) (use : c.p.usable z)
    (y : Sample) (ok : y.ok) (cap : y.onSet → initial y.x ≤ initial z)
    (width : y.role = Role.idle → 2*(y.d:ℤ) ≤ y.x.width) :
    let p := c.p
    let r := p.rule h t
    y.value 177 (bid p.offer) + ((if y.role = last then r.final y.e else 0) +
      (if y.gone then r.overflow y.e else 0)) + (p.credit:ℤ)*firstWeight z y ≤
      y.limit p.l + debit 177 p.offer p.l y + fee p.offer y + p.transfer y := by
  intro p r
  rw [translate 177 p.offer y ok]
  have live (hit : y.onSet) : P.valid y.x ∧ y.x.live = true ∧ c.p.active y.x := by
    have gr : y.graph := by
      unfold Sample.onSet Sample.gone at hit
      rcases hit with a|a|a <;> simp [Sample.graph,a]
    exact ⟨(ok.1 gr).1,(ok.1 gr).2.trans (decide_eq_true hit),
      decide_eq_true (by have := cap hit; have := use.1; omega)⟩
  have gone (hit : y.gone) : c.p.gone y.x := by
    obtain ⟨v,on,act⟩ := live (Or.inr hit)
    exact Plan.deletion cert.gone v on act
  cases e : y.role
  case stay =>
    obtain ⟨v,on,act⟩ := live (Or.inl e)
    have eq : p.offer.cost y.x = p.l.stay - P.stay p.offer.b (-20) y.x := by
      unfold Plan.offer
      dsimp only
      rw [if_pos (show P.valid y.x ∧ p.active y.x from ⟨v,act⟩)]
      rfl
    simp only [Sample.limit,debit,fee,Sample.gone,e,firstWeight,Plan.transfer,eq]
    simp [P]
  case pre =>
    have hit : y.gone := Or.inl e
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 hit
    have step := (of_decide_eq_true (List.all_eq_true.mp (gone hit) (y.e,y.B)
      (in_labels he hx lh ub))).1 (ok.2.2.1 e)
    have le : (p.credit:ℤ)*firstWeight z y ≤
        (if p.low ≤ P.height y.e y.B ∧ y.e = y.x.excess ∧ y.B = y.x.b then (p.credit:ℤ) else 0) := by
      unfold firstWeight
      split
      · rename_i same
        obtain ⟨_,hz,ee,bb⟩ := same
        rw [mul_one]
        rcases use.2 with zero|hi
        · change p.credit = 0 at zero
          simp [zero]
        · rw [if_pos (And.intro (show p.low ≤ P.height y.e y.B by rw [ee,bb]; exact hi)
            (And.intro (by rw [ee,First.same_iff.mp hz]) (by rw [bb,First.same_iff.mp hz])))]
      · rw [mul_zero]
        split <;> omega
    change pick P p.offer (-20) y.x true y.e y.B + (0 + r.overflow y.e) + (if p.low ≤ P.height y.e y.B ∧ y.e = y.x.excess ∧ y.B = y.x.b then (p.credit:ℤ) else 0) ≤ p.l.pre at step
    simp [Sample.limit,debit,fee,Sample.gone,e,Plan.transfer]
    unfold P at step le
    omega
  case last =>
    have hit : y.gone := Or.inr e
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 hit
    have step := (of_decide_eq_true (List.all_eq_true.mp (gone hit) (y.e,y.B)
      (in_labels he hx lh ub))).2 (ok.2.2.2.1 e)
    change pick P p.offer (-20) y.x false y.e y.B + (r.final y.e + r.overflow y.e) ≤ p.l.last at step
    simp [Sample.limit,debit,fee,Sample.gone,e,firstWeight,Plan.transfer]
    unfold P at step
    omega
  case idle =>
    have off : ¬y.onSet := by simp [Sample.onSet,Sample.gone,e]
    obtain ⟨v,h⟩ := ok.1 (by simp [Sample.graph,e])
    have step := cert.inactive v (h.trans (decide_eq_false off)) y.d (width e)
    change P.host p.offer.b 94 y.x + 2*P.line p.b 35 false y.d ≤ p.l.idle at step
    simp [Sample.limit,debit,fee,Sample.gone,e,firstWeight,Plan.transfer]
    omega
  case d0 =>
    change p.l.d0 = 0 at dz
    simp [Sample.limit,debit,fee,Sample.gone,e,firstWeight,Plan.transfer,dz]
    exact le_rfl
  case d1 => simp [Sample.limit,debit,fee,Sample.gone,e,firstWeight,Plan.transfer]

#print axioms Plan.cancel
#print axioms Plan.zero_rule
#print axioms Certified.pair
#print axioms Certified.row
end Erdos151.Cap21.Limit.PositiveScreen
