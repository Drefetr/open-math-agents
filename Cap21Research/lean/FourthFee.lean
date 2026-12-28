import FourthVector
import FourthBand
import MaxSchedule

namespace Erdos151.Cap21.Limit.StepFour
open MaxScreen Erdos151.Cap21.Replay
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Role PairedDual LiveCell Second

variable {c : Caps} {z : CutRow} {L : Profile} {D : ℤ} {U : Entries} {sharp : Bool}

variable {h t X a : ℕ} {b : Layers.Branch} {f : Fork.Support} {s : Charge}

variable {l u i : Counts}

def Between (i l u : Counts) :=
  l.c2 ≤ i.c2 ∧ i.c2 ≤ u.c2 ∧
  l.c3 ≤ i.c3 ∧ i.c3 ≤ u.c3 ∧
  l.c4 ≤ i.c4 ∧ i.c4 ≤ u.c4 ∧
  l.c5 ≤ i.c5 ∧ i.c5 ≤ u.c5 ∧
  l.c6 ≤ i.c6 ∧ i.c6 ≤ u.c6 ∧
  l.a ≤ i.a ∧ i.a ≤ u.a

def Charge.term (s : Charge) (p : Plan) (z : CutRow) (y : Sample) : ℤ :=
  (p.credit:ℤ)*firstWeight z y + ((s.w2*bandWeight 2 y +
    s.w3*bandWeight 3 y +
    s.w4*bandWeight 4 y +
    s.w5*bandWeight 5 y +
    s.w6*bandWeight 6 y +
    s.wide*wideWeight y) + s.rebate*(if y.role = pre then 1 else 0))

def pay (r : ℤ) (x y : ℕ) : ℤ := r * (if 0 ≤ r then (x:ℤ) else y)

def Charge.gain (s : Charge) (l u : Counts) : ℤ :=
  pay s.w2 l.c2 u.c2 +
    pay s.w3 l.c3 u.c3 +
    pay s.w4 l.c4 u.c4 +
    pay s.w5 l.c5 u.c5 +
    pay s.w6 l.c6 u.c6 +
    pay s.wide l.a u.a

def Charge.valid (s : Charge) (u : Counts) :=
  (u.c2 < 4 ∨ 0 ≤ s.w2) ∧
  (u.c3 < 4 ∨ 0 ≤ s.w3) ∧
  (u.c4 < 4 ∨ 0 ≤ s.w4) ∧
  (u.c5 < 4 ∨ 0 ≤ s.w5) ∧
  (u.c6 < 4 ∨ 0 ≤ s.w6) ∧
  (u.c4 < 4 ∨ s.wide = 0)

private theorem funding {j x y : ℕ} {r W : ℤ} (pos : 0 < D) (low : x ≤ j) (hi : j ≤ y)
    (bound : Clip D W j) (sign : y < 4 ∨ 0 ≤ r) :
    D*pay r x y ≤ r*W := by
  unfold pay
  split
  · rename_i hr
    have h := (mul_le_mul_of_nonneg_left (show (x:ℤ) ≤ j by omega) pos.le).trans bound.1
    linear_combination r*h
  · have h := mul_le_mul_of_nonneg_left (show (j:ℤ) ≤ y by omega) pos.le
    rw [bound.2 (by omega)]
    have hn : 0 ≤ -r := by omega
    linear_combination (-r)*h

set_option maxHeartbeats 1600000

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
    simpa only [Charge.term,wideWeight,bandWeight,if_neg e,e,false_and,if_false,mul_zero,add_zero]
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
    ((((((if 2 ≤ P.height y.e y.B then s.w2 else 0) +
      (if 3 ≤ P.height y.e y.B then s.w3 else 0)) +
      (if 4 ≤ P.height y.e y.B then s.w4 else 0)) +
      (if 5 ≤ P.height y.e y.B then s.w5 else 0)) +
      (if 6 ≤ P.height y.e y.B then s.w6 else 0)) +
      (if 4 ≤ y.x.a ∧ 4 ≤ P.height y.e y.B then s.wide else 0)) ≤ p.l.pre-s.rebate at step
  simp only [Sample.limit,debit,fee,Sample.gone,e,Plan.transfer,Charge.term,wideWeight,bandWeight,
    true_and,if_true,mul_ite,mul_one,mul_zero]
  unfold P at step le
  simp [Model.height,show (atOrder 177).width = 13 from rfl] at step le ⊢
  omega

theorem fundedTerm (p : Plan) (unit : firstUnit D L z) (live : jointLive 177 D L U)
    (ok : s.valid u) (band : Band D L i) (box : Between i l u) :
    D*((p.credit:ℤ)+s.gain l u+35*s.rebate) ≤ ws (withTags L (tags U)) (s.term p z) := by
  obtain ⟨a,b,c,d,e,f⟩ := ok
  obtain ⟨x2,y2,x3,y3,x4,y4,x5,y5,x6,y6,xa,ya⟩ := box
  have pos := live.1.1.1.2.1.1
  have h2 := funding pos x2 y2 band.two a
  have h3 := funding pos x3 y3 band.three b
  have h4 := funding pos x4 y4 band.four c
  have h5 := funding pos x5 y5 band.five d
  have h6 := funding pos x6 y6 band.six e
  have ha : D*pay s.wide l.a u.a ≤ s.wide * ws L wideWeight := by
    rcases f with h|h
    · have eq := band.tagged (by omega)
      by_cases good : 0 ≤ s.wide
      · exact funding pos xa ya ⟨eq.ge,fun _ => eq⟩ (Or.inr good)
      unfold pay
      rw [if_neg good,eq]
      have hb := mul_le_mul_of_nonneg_left (show (i.a:ℤ) ≤ u.a by omega) pos.le
      have hn : 0 ≤ -s.wide := by omega
      linear_combination (-s.wide)*hb
    · simp [pay,h]
  have npre : count (withTags L (tags U)) pre = 35*D := live.1.1.1.2.1.2.2.2.1
  unfold count at npre
  unfold Charge.term Charge.gain
  have transfer (b : ℤ) := At178.hostSum_eq L (tags U) (f:=bandWeight b)
    (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,bandWeight])
  rw [At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,
    Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,npre,
    At178.hostSum_eq L (tags U) (f:=firstWeight z)
      (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,firstWeight]),
    transfer,transfer,transfer,transfer,transfer,
    At178.hostSum_eq L (tags U) (f:=wideWeight)
      (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,wideWeight])]
  have le := mul_le_mul_of_nonneg_left unit.1 (Int.natCast_nonneg p.credit)
  unfold firstMass at le
  linear_combination le + h2 + h3 + h4 + h5 + h6 + ha

theorem pricedBound (paid : checkPre c.p s inputs)
    (ok : s.valid u) (band : Band D L i) (box : Between i l u) (cert : Certified c) (r : c.p.ready)
    (hf : c.p.high = 0 ∨ f.high = true)
    (use : c.p.usable z) (unit : firstUnit D L z)
    (profile : jointBare b f h a X 177 D L U sharp) :
    c.p.target + c.p.light*b.light + c.p.broad*b.broad + c.p.rate*((h:ℤ)+a) +
      c.p.fringe*h + (c.p.bare:ℤ)*X + (c.p.credit+s.gain l u+35*s.rebate) ≤ P.total c.p.l 94 35 := by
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
    (cert.pair (h:=h) (t:=a) r.2.1) (p.credit+s.gain l u+35*s.rebate) ?_
  have le := fundedTerm p unit live ok band box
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
end Erdos151.Cap21.Limit.StepFour
