import FrontierProfile
import FrontierCertificate

/-! Dual separation on the full weighted domain. Recombine both copies
    of each inactive degree with the host by a zero-sum transfer. -/
namespace Erdos151.Cap21.Limit.Frontier
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Role PairedDual LiveCell
open scoped Classical
noncomputable section

def direction : HostScalar.Direction := ⟨offer.b,offer.crossing,rule,0⟩

def pricedOffer : Offer :=
  {offer with cost := fun x => if P.valid x then limits.stay - P.stay offer.b (-20) x
    else HostScalar.cost P direction 35 (-20) x}

private theorem pair (x : CutRow) (on : x.live = true) (i j : ℕ) (hi : i ≤ 21) (hj : j ≤ 21)
    (width : (i:ℤ)+j ≤ x.width) (u : Label) (ok : Valid 6 x ((i:ℤ)+j) u) :
    P.line pricedOffer.b 35 true i + P.line pricedOffer.b 35 true j +
      rule.reward pricedOffer x ((i:ℤ)+j) u ≤ 2*limits.d1 + pricedOffer.cost x := by
  rw [show limits.d1 = 0 from rfl,mul_zero,zero_add]
  change P.line offer.b 35 true i + P.line offer.b 35 true j + reward x ((i:ℤ)+j) u ≤
    if P.valid x then limits.stay - P.stay offer.b (-20) x
    else HostScalar.cost P direction 35 (-20) x
  split
  · rename_i v
    have := certified.survivor v on i j hi hj ok
    omega
  · exact HostScalar.cost_bound (p:=P) (m:=(-20)) (k:=35) direction x hi hj width ok

def transfer (y : Sample) : ℤ :=
  if y.role = Role.idle then -2*P.line offer.b 35 false y.d
  else if y.role = d0 then P.line offer.b 35 false y.d else 0

theorem cancel (L : Profile) (U : Entries) :
    ws (withTags L (tags U)) transfer = 0 := by
  have one (i) : ws (terminalSide L (tags U) i) transfer =
      ws L (fun y => if y.role = Role.idle then P.line offer.b 35 false y.d else 0) := by
    rw [terminalSide,At178.ws_append]
    have zero : ws ((tags U).map fun a => (a.count,⟨d1,⟨0,0,0,0,false⟩,0,0,a.degree i⟩))
        transfer = 0 := by simp [ws,transfer,Function.comp_def]
    rw [zero,add_zero]
    induction L with
    | nil => rfl
    | cons u us ih =>
      by_cases h : u.2.role = Role.idle <;> simp [ws,transfer,h] at ih ⊢ <;> exact ih
  rw [withTags,At178.ws_append,At178.ws_append,one,one]
  clear one
  induction L with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨a,⟨g,x,e,B,d⟩⟩ := u
    cases g <;> simp [ws,Sample.graph,transfer] at ih ⊢ <;> linarith only [ih]

private theorem row (y : Sample) (ok : y.ok)
    (width : y.role = Role.idle → 2*(y.d:ℤ) ≤ y.x.width) :
    y.value 177 (bid pricedOffer) + ((if y.role = last then rule.final y.e else 0) +
      (if y.gone then rule.overflow y.e else 0)) + supplies rates y ≤
      y.limit limits + PairedDual.debit 177 pricedOffer limits y + fee pricedOffer y + transfer y := by
  rw [translate 177 pricedOffer y ok]
  have live (hit : y.onSet) : P.valid y.x ∧ y.x.live = true := by
    have gr : y.graph := by
      unfold Sample.onSet Sample.gone at hit
      rcases hit with a|a|a <;> simp [Sample.graph,a]
    exact ⟨(ok.1 gr).1,(ok.1 gr).2.trans (decide_eq_true hit)⟩
  cases e : y.role
  case stay =>
    obtain ⟨v,_⟩ := live (Or.inl e)
    simp [Sample.limit,PairedDual.debit,fee,Sample.gone,e,transfer,supplies,pricedOffer,v,P] at *
  case pre =>
    have hit : y.gone := Or.inl e
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 hit
    obtain ⟨v,on⟩ := live (Or.inr hit)
    have step := (deletion v on he hx lh ub).1 (ok.2.2.1 e)
    simp [Sample.limit,PairedDual.debit,fee,Sample.gone,e,transfer,rule,supplies]
    change pick P offer (-20) y.x true y.e y.B + offer.fee y.x + income rates y.x.q y.e y.B ≤
      limits.pre + offer.fee y.x
    omega
  case last =>
    have hit : y.gone := Or.inr e
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 hit
    obtain ⟨v,on⟩ := live (Or.inr hit)
    have step := (deletion v on he hx lh ub).2 (ok.2.2.2.1 e)
    simp [Sample.limit,PairedDual.debit,fee,Sample.gone,e,transfer,rule,supplies]
    change pick P offer (-20) y.x false y.e y.B + offer.fee y.x + final y.e + income rates y.x.q y.e y.B ≤
      limits.last + offer.fee y.x
    omega
  case idle =>
    have off : ¬y.onSet := by simp [Sample.onSet,Sample.gone,e]
    obtain ⟨v,h⟩ := ok.1 (by simp [Sample.graph,e])
    have step := certified.inactive v (h.trans (decide_eq_false off)) y.d y.d
      ok.2.2.2.2 ok.2.2.2.2 (by have := width e; omega)
    simp [Sample.limit,PairedDual.debit,fee,Sample.gone,e,transfer,supplies]
    change P.host offer.b 94 y.x + 2*P.line offer.b 35 false y.d ≤ limits.idle
    omega
  case d0 =>
    simp [Sample.limit,PairedDual.debit,fee,Sample.gone,e,transfer,supplies,show limits.d0 = 0 from rfl]
    exact le_rfl
  case d1 => simp [Sample.limit,PairedDual.debit,fee,Sample.gone,e,transfer,supplies]

/-- Universal obstruction to feasibility after adding the threshold cuts.
    Even the earlier discrete constraints may be dropped. -/
theorem noProfile {D : ℤ} {L : Profile} {U : Entries} (live : jointLive 177 D L U)
    (energy : 60*D ≤ excessScore L U) (h : frontiers L U) : False := by
  have price := funded live energy h
  have bot := sortedLower live pricedOffer rule limits (-ws (withTags L (tags U)) (supplies rates))
    price pair 0 (by
      rw [mul_zero,add_zero,sub_neg_eq_add,← At178.ws_plus]
      refine le_trans ?_ (le_of_eq (add_zero _))
      conv_rhs => rhs; rw [← cancel L U]
      rw [← At178.ws_plus]
      apply Seven.ws_mono
      intro u hu
      refine row u.2 (of_decide_eq_true (List.all_eq_true.mp live.1.1.1.2.1.2.1 u hu)) ?_
      intro off
      have gr : u.2.graph := by simp [Sample.graph,off]
      have out (i) : u ∉ terminalSide L (tags U) i := by
        intro bad
        simp only [terminalSide,List.mem_append,List.mem_map] at bad
        rcases bad with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp [Sample.graph] at gr
      simp only [withTags,List.mem_append,out,or_false] at hu
      exact ((of_decide_eq_true (List.all_eq_true.mp live.1.1.1.1 u (List.mem_filter.mp hu).1)).2.2 off).2)
  change P.target offer.b 94 35 (-20) + bonus + 0 ≤ P.total limits 94 35 at bot
  rw [totals.1,totals.2] at bot
  omega

#print axioms cancel
#print axioms noProfile
end
end Erdos151.Cap21.Limit.Frontier
