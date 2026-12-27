import ThirdVector
import ThirdBand
import MaxSchedule

namespace Erdos151.Cap21.Limit.StepThree
open MaxScreen Erdos151.Cap21.Replay
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Role PairedDual LiveCell Second

variable {c : Caps} {z : CutRow} {L : Profile} {D : ℤ} {U : Entries} {sharp : Bool}

variable {h t X a : ℕ} {b : Layers.Branch} {f : Fork.Support} {s : Charge}

def Charge.term (s : Charge) (p : Plan) (z : CutRow) (y : Sample) : ℤ :=
  (p.credit:ℤ)*firstWeight z y + (((s.pos*bandWeight s.low y + s.neg*bandWeight s.high y) +
    s.second*bandWeight 4 y) + s.rebate*(if y.role = pre then 1 else 0))

def Charge.bonus (s : Charge) : ℤ :=
  3*s.pos + 2*s.neg + (if s.second < 0 then s.second else 2*s.second) + 35*s.rebate

def Charge.valid (s : Charge) (t : ℕ) (large : Bool) :=
  (s.pos = 0 ∨ (0 ≤ s.pos ∧ 2 ≤ t ∧ s.low ≤ t)) ∧
  (s.neg = 0 ∨ (s.neg ≤ 0 ∧ t ≤ 3 ∧ (t:ℤ) < s.high)) ∧
  (if large then 0 ≤ s.second else s.second ≤ 0)

def bucket (w : State) : ℕ := min 4 (max 1 (w.score-26).toNat)

/-- Only the three thresholds 2, 3 and 4 are needed by this schedule.
    A bucket of 1 includes the entire lower tail and 4 the upper tail. -/
def Band (D : ℤ) (L : Profile) (i : ℕ) :=
  1 ≤ i ∧ i ≤ 4 ∧
    (2 ≤ i → 3*D ≤ ws L (bandWeight i)) ∧
    (i ≤ 3 → ws L (bandWeight (i+1)) ≤ 2*D)

theorem toBand {v w : State} (pos : 0 < D) (unit : thirdUnit D L z v w) :
    Band D L (bucket w) := by
  refine ⟨by unfold bucket; omega,by unfold bucket; omega,?_,?_⟩
  · intro hi
    exact unit.lower (by unfold bucket at *; omega)
  · intro lo
    exact unit.upper pos (by unfold bucket at *; omega)

private theorem mass_mono {i j : ℤ} (le : i ≤ j) :
    ws L (bandWeight j) ≤ ws L (bandWeight i) := by
  apply Seven.ws_mono
  intro x _
  unfold bandWeight
  split
  · rename_i h
    rw [if_pos ⟨h.1,le.trans h.2⟩]
  · split <;> decide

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
    (((if s.low ≤ P.height y.e y.B then s.pos else 0) +
      (if s.high ≤ P.height y.e y.B then s.neg else 0)) +
      (if 4 ≤ P.height y.e y.B then s.second else 0)) ≤ p.l.pre-s.rebate at step
  simp only [Sample.limit,debit,fee,Sample.gone,e,Plan.transfer,Charge.term,bandWeight,
    true_and,if_true,mul_ite,mul_one,mul_zero]
  unfold P at step le
  simp [Model.height,show (atOrder 177).width = 13 from rfl] at step le ⊢
  omega

variable {large : Bool}

theorem fundedTerm (p : Plan) (unit : firstUnit D L z) (live : jointLive 177 D L U)
    (ok : s.valid t large) (band : Band D L t) (regime : side L D 4 large) :
    D*((p.credit:ℤ)+s.bonus) ≤ ws (withTags L (tags U)) (s.term p z) := by
  obtain ⟨lo,hi,sign⟩ := ok
  have left : D*(3*s.pos) ≤ s.pos * ws L (bandWeight s.low) := by
    rcases lo with eq|⟨hp,a,b⟩
    · simp [eq]
    have le := mul_le_mul_of_nonneg_left ((band.2.2.1 a).trans (mass_mono b)) hp
    linear_combination le
  have right : D*(2*s.neg) ≤ s.neg * ws L (bandWeight s.high) := by
    rcases hi with eq|⟨hn,a,b⟩
    · simp [eq]
    have le := mul_le_mul_of_nonpos_left ((mass_mono (L:=L) (i:=t+1) (j:=s.high)
      (by omega)).trans (band.2.2.2 a)) hn
    linear_combination le
  have two : D*(if s.second < 0 then s.second else 2*s.second) ≤
      s.second * ws L (bandWeight 4) := by
    unfold side at regime
    cases large
    · change s.second ≤ 0 at sign
      have le := mul_le_mul_of_nonpos_left (show ws L _ ≤ D from regime) sign
      split
      · exact (mul_comm _ _).le.trans le
      · rw [show s.second = 0 by omega]; simp
    · change 0 ≤ s.second at sign
      have le := mul_le_mul_of_nonneg_left (show 2*D ≤ ws L _ from regime) sign
      rw [if_neg (not_lt.mpr sign)]
      linear_combination le
  have npre : count (withTags L (tags U)) pre = 35*D := live.1.1.1.2.1.2.2.2.1
  unfold count at npre
  unfold Charge.term Charge.bonus
  have transfer (b : ℤ) := At178.hostSum_eq L (tags U) (f:=bandWeight b)
    (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,bandWeight])
  rw [At178.ws_plus,At178.ws_plus,At178.ws_plus,At178.ws_plus,
    Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,npre,
    At178.hostSum_eq L (tags U) (f:=firstWeight z)
      (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,firstWeight]),
    transfer,transfer,transfer]
  have le := mul_le_mul_of_nonneg_left unit.1 (Int.natCast_nonneg p.credit)
  unfold firstMass at le
  linear_combination le + left + right + two

theorem pricedBound (paid : checkPre c.p s inputs)
    (ok : s.valid t large) (band : Band D L t) (regime : side L D 4 large) (cert : Certified c) (r : c.p.ready)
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
  have le := fundedTerm p unit live ok band regime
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


#print axioms toBand
#print axioms chargedRow
#print axioms fundedTerm
#print axioms pricedBound
end Erdos151.Cap21.Limit.StepThree
