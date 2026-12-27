import SecondVector
import SecondBand
import MaxSchedule

namespace Erdos151.Cap21.Limit.StepTwo
open MaxScreen Erdos151.Cap21.Replay
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Role PairedDual LiveCell

variable {c : Caps} {z : CutRow} {L : Profile} {D : ℤ} {U : Entries} {sharp : Bool}

variable {h t X a : ℕ} {b : Layers.Branch} {f : Fork.Support} {s : Charge}

def Charge.term (s : Charge) (p : Plan) (z : CutRow) (y : Sample) : ℤ :=
  (p.credit:ℤ)*firstWeight z y + (s.rate*bandWeight s.threshold y +
    s.rebate*(if y.role = pre then 1 else 0))

def Charge.bonus (s : Charge) : ℤ :=
  (if s.rate < 0 then s.rate else 2*s.rate) + 35*s.rebate

def Charge.valid (s : Charge) (threshold : ℤ) (large : Bool) :=
  s.rate = 0 ∨ s.threshold = threshold ∧ (if large then 0 ≤ s.rate else s.rate ≤ 0)

set_option maxHeartbeats 600000

theorem chargedRow (paid : checkPre c.p s inputs) (cert : Certified c) (dz : c.p.l.d0 = 0) (use : c.p.usable z)
    (y : Sample) (ok : y.ok) (cap : y.onSet → initial y.x ≤ initial z)
    (width : y.role = Role.idle → 2*(y.d:ℤ) ≤ y.x.width) :
    let p := c.p
    let r := p.rule h t
    y.value 177 (bid p.offer) + ((if y.role = last then r.final y.e else 0) +
      (if y.gone then r.overflow y.e else 0)) + s.term p z y ≤
      y.limit p.l + debit 177 p.offer p.l y + fee p.offer y + p.transfer y := by
  intro p r
  by_cases e : y.role = pre
  case neg =>
    simpa only [Charge.term,bandWeight,if_neg e,e,false_and,if_false,mul_zero,add_zero]
      using cert.row (h:=h) (t:=t) dz use y ok cap width
  rw [translate 177 p.offer y ok]
  have live (hit : y.onSet) : P.valid y.x ∧ y.x.live = true ∧ c.p.active y.x := by
    have gr : y.graph := by
      unfold Sample.onSet Sample.gone at hit
      rcases hit with a|a|a <;> simp [Sample.graph,a]
    exact ⟨(ok.1 gr).1,(ok.1 gr).2.trans (decide_eq_true hit),
      decide_eq_true (by have := cap hit; have := use.1; omega)⟩
  have hit : y.gone := Or.inl e
  obtain ⟨he,hx,lh,ub⟩ := ok.2.1 hit
  obtain ⟨v,on,act⟩ := live (Or.inr hit)
  have step := pre_bound paid v on act he hx lh ub (ok.2.2.1 e)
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
  change pick P p.offer (-20) y.x true y.e y.B + (0 + r.overflow y.e) + (if p.low ≤ P.height y.e y.B ∧ y.e = y.x.excess ∧ y.B = y.x.b then (p.credit:ℤ) else 0) +
    (if s.threshold ≤ P.height y.e y.B then s.rate else 0) ≤ p.l.pre-s.rebate at step
  simp [Sample.limit,debit,fee,Sample.gone,e,Plan.transfer,Charge.term,bandWeight]
  unfold P at step le
  change _ + (if s.threshold ≤ 3*y.e+2*y.B-26 then s.rate else 0) ≤ _ at step
  split <;> rename_i test <;> simp only [test,if_true,if_false] at step ⊢ <;> omega

variable {threshold : ℤ} {large : Bool}

theorem fundedTerm (p : Plan) (unit : firstUnit D L z) (live : jointLive 177 D L U)
    (ok : s.valid threshold large) (regime : side L D threshold large) :
    D*((p.credit:ℤ)+s.bonus) ≤ ws (withTags L (tags U)) (s.term p z) := by
  have hi : D*(if s.rate < 0 then s.rate else 2*s.rate) ≤
      s.rate * ws L (bandWeight s.threshold) := by
    rcases ok with eq|⟨rfl,sign⟩
    · simp [eq]
    unfold side at regime
    cases large
    · change s.rate ≤ 0 at sign
      have le := mul_le_mul_of_nonpos_left (show ws L _ ≤ D from regime) sign
      split
      · exact (mul_comm _ _).le.trans le
      · rw [show s.rate = 0 by omega]; simp
    · change 0 ≤ s.rate at sign
      have le := mul_le_mul_of_nonneg_left (show 2*D ≤ ws L _ from regime) sign
      rw [if_neg (not_lt.mpr sign)]
      linear_combination le
  have npre : count (withTags L (tags U)) pre = 35*D := live.1.1.1.2.1.2.2.2.1
  unfold count at npre
  unfold Charge.term Charge.bonus
  rw [At178.ws_plus,At178.ws_plus,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,npre,
    At178.hostSum_eq L (tags U) (f:=firstWeight z)
      (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,firstWeight]),
    At178.hostSum_eq L (tags U) (f:=bandWeight s.threshold)
      (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,bandWeight])]
  have le := mul_le_mul_of_nonneg_left unit.1 (Int.natCast_nonneg p.credit)
  unfold firstMass at le
  linear_combination le + hi

theorem pricedBound (paid : checkPre c.p s inputs)
    (ok : s.valid threshold large) (regime : side L D threshold large) (cert : Certified c) (r : c.p.ready)
    (hf : c.p.high = 0 ∨ f.high = true)
    (use : c.p.usable z) (unit : firstUnit D L z)
    (profile : jointBare b f h a X 177 D L U sharp) :
    c.p.target + c.p.light*b.light + c.p.broad*b.broad + c.p.rate*((h:ℤ)+a) +
      c.p.fringe*h + (c.p.bare:ℤ)*X + (c.p.credit+s.bonus) ≤ P.total c.p.l 94 35 := by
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
    (cert.pair (h:=h) (t:=a) r.2.1) (p.credit+s.bonus) ?_
  have le := fundedTerm p unit live ok regime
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
  refine chargedRow paid cert (h:=h) (t:=a) r.1 use u.2
    (of_decide_eq_true (List.all_eq_true.mp live.1.1.1.2.1.2.1 u hu)) ?_ ?_
  · intro on
    have gr : u.2.graph := by
      rcases on with a|a|a <;> simp [Sample.graph,a]
    exact of_decide_eq_true (List.all_eq_true.mp unit.2 u (mem gr)) on
  · intro off
    have gr : u.2.graph := by simp [Sample.graph,off]
    exact ((of_decide_eq_true (List.all_eq_true.mp live.1.1.1.1 u (mem gr))).2.2 off).2


#print axioms chargedRow
#print axioms fundedTerm
#print axioms pricedBound
end Erdos151.Cap21.Limit.StepTwo
