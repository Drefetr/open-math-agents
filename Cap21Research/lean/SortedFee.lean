import SortedDebit

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 5000000
open Erdos151.Cap21.Replay
open StepSix (Clip)
open Role PairedDual Second

variable {c : Caps} {z : CutRow} {L : Profile} {D : ℤ} {U : Entries} {sharp : Bool}
variable {h X a : ℕ} {b : Layers.Branch} {f : Fork.Support} {s : Charge}
variable {l u i : Counts} {r : Terms}

def Between (i l u : Counts) :=
  l.c0 ≤ i.c0 ∧ i.c0 ≤ u.c0 ∧
  l.c1 ≤ i.c1 ∧ i.c1 ≤ u.c1 ∧
  l.c2 ≤ i.c2 ∧ i.c2 ≤ u.c2 ∧
  l.c3 ≤ i.c3 ∧ i.c3 ≤ u.c3 ∧
  l.c4 ≤ i.c4 ∧ i.c4 ≤ u.c4 ∧
  l.c5 ≤ i.c5 ∧ i.c5 ≤ u.c5 ∧
  l.c6 ≤ i.c6 ∧ i.c6 ≤ u.c6 ∧
  l.c7 ≤ i.c7 ∧ i.c7 ≤ u.c7 ∧
  l.c8 ≤ i.c8 ∧ i.c8 ≤ u.c8 ∧
  l.c9 ≤ i.c9 ∧ i.c9 ≤ u.c9 ∧
  l.c10 ≤ i.c10 ∧ i.c10 ≤ u.c10 ∧
  l.c11 ≤ i.c11 ∧ i.c11 ≤ u.c11

def Charge.term (s : Charge) (p : Plan) (z : CutRow) (y : Sample) : ℤ :=
  (p.credit:ℤ)*firstWeight z y + (s.w0*bandWeight (-1) y +
    s.w1*bandWeight (0) y +
    s.w2*bandWeight (1) y +
    s.w3*bandWeight (2) y +
    s.w4*bandWeight (3) y +
    s.w5*bandWeight (4) y +
    s.w6*bandWeight (5) y +
    s.w7*bandWeight (6) y +
    s.w8*bandWeight (7) y +
    s.w9*bandWeight (8) y +
    s.w10*bandWeight (9) y +
    s.w11*bandWeight (10) y)

def pay (r : ℤ) (x y : ℕ) : ℤ := r * (if 0 ≤ r then (x:ℤ) else y)

def Charge.gain (s : Charge) (l u : Counts) : ℤ :=
  pay s.w0 l.c0 u.c0 +
  pay s.w1 l.c1 u.c1 +
  pay s.w2 l.c2 u.c2 +
  pay s.w3 l.c3 u.c3 +
  pay s.w4 l.c4 u.c4 +
  pay s.w5 l.c5 u.c5 +
  pay s.w6 l.c6 u.c6 +
  pay s.w7 l.c7 u.c7 +
  pay s.w8 l.c8 u.c8 +
  pay s.w9 l.c9 u.c9 +
  pay s.w10 l.c10 u.c10 +
  pay s.w11 l.c11 u.c11

def Charge.valid (s : Charge) (u : Counts) :=
  (u.c0 < 6 ∨ 0 ≤ s.w0) ∧
  (u.c1 < 6 ∨ 0 ≤ s.w1) ∧
  (u.c2 < 6 ∨ 0 ≤ s.w2) ∧
  (u.c3 < 6 ∨ 0 ≤ s.w3) ∧
  (u.c4 < 6 ∨ 0 ≤ s.w4) ∧
  (u.c5 < 6 ∨ 0 ≤ s.w5) ∧
  (u.c6 < 6 ∨ 0 ≤ s.w6) ∧
  (u.c7 < 6 ∨ 0 ≤ s.w7) ∧
  (u.c8 < 6 ∨ 0 ≤ s.w8) ∧
  (u.c9 < 6 ∨ 0 ≤ s.w9) ∧
  (u.c10 < 6 ∨ 0 ≤ s.w10) ∧
  (u.c11 < 6 ∨ 0 ≤ s.w11)

private theorem funding {j x y : ℕ} {r W : ℤ} (pos : 0 < D) (low : x ≤ j) (hi : j ≤ y)
    (bound : Clip D W j) (sign : y < 6 ∨ 0 ≤ r) :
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

set_option maxHeartbeats 5200000

theorem chargedRow (paid : checked c.p r s) (cert : PricedRows r c) (dz : c.p.l.d0 = 0) (use : c.p.usable z)
    (y : Sample) (ok : y.ok) (cap : y.onSet → initial y.x ≤ initial z)
    (width : y.role = Role.idle → 2*(y.d:ℤ) ≤ y.x.width) :
    let p := c.p
    let rule := r.rule p
    y.value 177 (bid (r.offer p)) + ((if y.role = last then rule.final y.e else 0) +
      (if y.gone then rule.overflow y.e else 0)) + s.term p z y - s.invoice r y ≤
      y.limit p.l + debit 177 (r.offer p) p.l y + fee (r.offer p) y + p.transfer y := by
  intro p rule
  rw [translate 177 (r.offer p) y ok]
  have live (hit : y.onSet) : P.valid y.x ∧ y.x.live = true ∧ c.p.active y.x := by
    have gr : y.graph := by
      unfold Sample.onSet Sample.gone at hit
      rcases hit with a|a|a <;> simp [Sample.graph,a]
    exact ⟨(ok.1 gr).1,(ok.1 gr).2.trans (decide_eq_true hit),
      decide_eq_true (by have := cap hit; have := use.1; omega)⟩
  cases e : y.role
  case stay =>
    obtain ⟨v,on,act⟩ := live (Or.inl e)
    have eq : (r.offer p).cost y.x = p.l.stay - P.stay (r.offer p).b (-20) y.x := by
      unfold Terms.offer
      dsimp only
      rw [if_pos (show P.valid y.x ∧ p.active y.x from ⟨v,act⟩)]
      rfl
    simp only [Sample.limit,debit,fee,Sample.gone,e,firstWeight,Plan.transfer,Charge.invoice,Charge.term,bandWeight,eq]
    simp [P]
  case pre =>
    have hit : y.gone := Or.inl e
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 hit
    obtain ⟨v,on,act⟩ := live (Or.inr hit)
    have step := (deletion paid v on act he hx lh ub).1 (ok.2.2.1 e)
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
    change pick P (r.offer p) (-20) y.x true y.e y.B + (0 + rule.overflow y.e) - s.tax r y.x + (if p.low ≤ P.height y.e y.B ∧ y.e = y.x.excess ∧ y.B = y.x.b then (p.credit:ℤ) else 0) +
       ((((((((((((if (-1) ≤ P.height y.e y.B then s.w0 else 0) +
         (if 0 ≤ P.height y.e y.B then s.w1 else 0)) +
         (if 1 ≤ P.height y.e y.B then s.w2 else 0)) +
         (if 2 ≤ P.height y.e y.B then s.w3 else 0)) +
         (if 3 ≤ P.height y.e y.B then s.w4 else 0)) +
         (if 4 ≤ P.height y.e y.B then s.w5 else 0)) +
         (if 5 ≤ P.height y.e y.B then s.w6 else 0)) +
         (if 6 ≤ P.height y.e y.B then s.w7 else 0)) +
         (if 7 ≤ P.height y.e y.B then s.w8 else 0)) +
         (if 8 ≤ P.height y.e y.B then s.w9 else 0)) +
         (if 9 ≤ P.height y.e y.B then s.w10 else 0)) +
         (if 10 ≤ P.height y.e y.B then s.w11 else 0)) ≤ p.l.pre at step
    simp only [Sample.limit,debit,fee,Sample.gone,e,Plan.transfer,Charge.invoice,Charge.term,bandWeight,true_and,mul_ite,mul_one,mul_zero]
    unfold P at step le
    simp [Model.height,show (atOrder 177).width = 13 from rfl] at step le ⊢
    omega
  case last =>
    have hit : y.gone := Or.inr e
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 hit
    obtain ⟨v,on,act⟩ := live (Or.inr hit)
    have step := (deletion paid v on act he hx lh ub).2 (ok.2.2.2.1 e)
    change pick P (r.offer p) (-20) y.x false y.e y.B + (rule.final y.e + rule.overflow y.e) - s.tax r y.x ≤ p.l.last at step
    simp [Sample.limit,debit,fee,Sample.gone,e,firstWeight,Plan.transfer,Charge.invoice,Charge.term,bandWeight]
    unfold P at step
    omega
  case idle =>
    have off : ¬y.onSet := by simp [Sample.onSet,Sample.gone,e]
    obtain ⟨v,h⟩ := ok.1 (by simp [Sample.graph,e])
    have step := cert.inactive v (h.trans (decide_eq_false off)) y.d (width e)
    change P.host (r.offer p).b 94 y.x + 2*P.line p.b 35 false y.d ≤ p.l.idle at step
    simp [Sample.limit,debit,fee,Sample.gone,e,firstWeight,Plan.transfer,Charge.invoice,Charge.term,bandWeight]
    omega
  case d0 =>
    change p.l.d0 = 0 at dz
    simp [Sample.limit,debit,fee,Sample.gone,e,firstWeight,Plan.transfer,Charge.invoice,Charge.term,bandWeight,dz]
    exact le_rfl
  case d1 => simp [Sample.limit,debit,fee,Sample.gone,e,firstWeight,Plan.transfer,Charge.invoice,Charge.term,bandWeight]

theorem fundedTerm (p : Plan) (unit : firstUnit D L z) (live : jointLive 177 D L U)
    (ok : s.valid u) (band : Band D L i) (box : Between i l u) :
    D*((p.credit:ℤ)+s.gain l u) ≤ ws (withTags L (tags U)) (s.term p z) := by
  obtain ⟨o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10,o11⟩ := ok
  obtain ⟨x0,y0,x1,y1,x2,y2,x3,y3,x4,y4,x5,y5,x6,y6,x7,y7,x8,y8,x9,y9,x10,y10,x11,y11⟩ := box
  have pos := live.1.1.1.2.1.1
  have h0 := funding pos x0 y0 band.neg o0
  have h1 := funding pos x1 y1 band.zero o1
  have h2 := funding pos x2 y2 band.one o2
  have h3 := funding pos x3 y3 band.two o3
  have h4 := funding pos x4 y4 band.three o4
  have h5 := funding pos x5 y5 band.four o5
  have h6 := funding pos x6 y6 band.five o6
  have h7 := funding pos x7 y7 band.six o7
  have h8 := funding pos x8 y8 band.seven o8
  have h9 := funding pos x9 y9 band.eight o9
  have h10 := funding pos x10 y10 band.nine o10
  have h11 := funding pos x11 y11 band.ten o11
  unfold Charge.term Charge.gain
  have transfer (b : ℤ) := At178.hostSum_eq L (tags U) (f:=bandWeight b)
    (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,bandWeight])
  rw [At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,
    At178.hostSum_eq L (tags U) (f:=firstWeight z)
      (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,firstWeight]),
    transfer,transfer,transfer,transfer,transfer,transfer,transfer,transfer,transfer,transfer,transfer,transfer]
  have le := mul_le_mul_of_nonneg_left unit.1 (Int.natCast_nonneg p.credit)
  unfold firstMass at le
  linear_combination le + h0 + h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 + h10 + h11

theorem pricedBound (paid : checked c.p r s)
    (ok : s.valid u) (band : Band D L i) (box : Between i l u) (cert : PricedRows r c) (rd : r.ready c.p)
    (debt : r.reserve = 0 ∨ Debit D L U z s.second)
    (hf : c.p.high = 0 ∨ f.high = true)
    (use : c.p.usable z) (unit : firstUnit D L z)
    (profile : jointBare b f h a X 177 D L U sharp) :
    r.target c.p + r.light c.p*b.light + r.broad c.p*b.broad + c.p.rate*((h:ℤ)+a) +
      c.p.fringe*h + (c.p.bare:ℤ)*X - s.refund r c.p + (c.p.credit+s.gain l u) ≤ P.total c.p.l 94 35 := by
  let p := c.p
  have live := profile.1.live
  have eq : r.target p + r.light p*b.light + r.broad p*b.broad + p.rate*((h:ℤ)+a) +
      p.fringe*h + (p.bare:ℤ)*X - s.refund r p =
      P.target p.b 94 35 (-20) + (adjusted s r p b h a X).bonus P := by
    simp only [adjusted,Terms.target,Terms.adjusted]
    ring
  rw [eq]
  refine sortedLower live (r.offer p) (adjusted s r p b h a X) p.l
    (ws (withTags L (tags U)) (s.invoice r)) (absorb s r p rd hf profile use debt)
    (cert.pair rd.2.1) (p.credit+s.gain l u) ?_
  have le := fundedTerm p unit live ok band box
  refine le_trans (add_le_add le_rfl le) ?_
  rw [sub_add_eq_add_sub,← At178.ws_plus]
  refine le_trans ?_ (le_of_eq (add_zero _))
  conv_rhs => rhs; rw [← p.cancel L U]
  rw [← At178.ws_plus, sub_le_iff_le_add,← At178.ws_plus]
  apply Seven.ws_mono
  intro u hu
  have mem (gr : u.2.graph) : u ∈ L := by
    have off (i) : u ∉ terminalSide L (tags U) i := by
      intro bad
      simp only [terminalSide,List.mem_append,List.mem_map] at bad
      rcases bad with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp [Sample.graph] at gr
    simp only [withTags,List.mem_append,off,or_false] at hu
    exact (List.mem_filter.mp hu).1
  apply sub_le_iff_le_add.mp
  refine chargedRow paid cert rd.1 use u.2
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
end Erdos151.Cap21.Limit.Sorted
