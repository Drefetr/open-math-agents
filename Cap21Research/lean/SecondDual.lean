import SecondPrices
import ZDual

/-! A whole ordered pair obstructs any separating price chosen after
    seeing both hosts, both states and the four integer counts. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role PairedDual
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live (HostRule)
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Fork (Support Prices)
open Erdos151.PriceCheck.Paired.Live.Second
open Erdos151.Cap19 (Bounds)

variable {b : Branch} {f : Support} {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    {z : CutRow} {a : Offer} {w : Prices} {l : Bounds} {c : Premium} {v : State}


def premiumRow (z : CutRow) (v : State) (c : Premium) (y : Sample) : ℤ :=
  if y.role = pre then c.pay z v y.x y.e y.B else 0

theorem secondUnit.paid (unit : secondUnit D L z v) (c : Premium) (U : Entries) :
    D*c.target z v ≤ ws (withTags L (tags U)) (premiumRow z v c) := by
  have eq : premiumRow z v c = fun y => (c.one:ℤ)*firstWeight z y +
      (c.two:ℤ)*stepWeight v y + c.higher*above v y := by
    funext y
    by_cases h : y.role = pre <;>
      simp [h,premiumRow,Premium.pay,firstWeight,stepWeight,above,mul_ite]
  rw [At178.hostSum_eq L (tags U) (f:=premiumRow z v c)
    (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,premiumRow]),eq,
    At178.ws_plus,At178.ws_plus,Seven.ws_mul,Seven.ws_mul,Seven.ws_mul,unit.2.2.2]
  have one := mul_le_mul_of_nonneg_left unit.1.1 (Int.natCast_nonneg c.one)
  have two := mul_le_mul_of_nonneg_left unit.2.2.1 (Int.natCast_nonneg c.two)
  unfold firstMass at one
  unfold Premium.target
  rw [mul_add,mul_add]
  refine add_le_add (add_le_add (by rw [mul_comm]; exact one) ?_) ?_
  · split <;> rename_i h <;> simp only [h,if_true,if_false] at two <;> linear_combination two
  · split <;> simp [mul_comm]

private theorem row {rule : HostRule} (fit : Columns z v c (atOrder n) a rule 94 35 (-20) l)
    (y : Sample) (ok : y.ok) (cap : y.onSet → initial y.x ≤ initial z) :
    let r := rule
    y.value n (bid a) + ((if y.role = last then r.final y.e else 0) +
      (if y.gone then r.overflow y.e else 0)) + premiumRow z v c y ≤
      y.limit l + debit n a l y + fee a y := by
  intro rates
  rw [translate n a y ok]
  have live (h : y.onSet) : ValidRow y.x ∧ y.x.live = true := by
    have g : y.graph := by
      unfold Sample.onSet Sample.gone at h
      rcases h with r|r|r <;> simp [Sample.graph,r]
    exact ⟨(ok.1 g).1,(ok.1 g).2.trans (decide_eq_true h)⟩
  cases r : y.role
  case stay =>
    obtain ⟨v,on⟩ := live (Or.inl r)
    have h := fit.stay y.x v on (cap (Or.inl r))
    simp [Sample.limit,debit,fee,Sample.gone,premiumRow,r]
    omega
  case pre =>
    have gone : y.gone := Or.inl r
    obtain ⟨v,on⟩ := live (Or.inr gone)
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 gone
    have step := fit.pre y.x v on (cap (Or.inr gone)) _ _ he hx lh ub (ok.2.2.1 r)
    simp [Sample.limit,debit,fee,gone,r,premiumRow,rates,HostRule.deletion] at step ⊢
    omega
  case last =>
    have gone : y.gone := Or.inr r
    obtain ⟨v,on⟩ := live (Or.inr gone)
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 gone
    have step := fit.last y.x v on (cap (Or.inr gone)) _ _ he hx lh ub (ok.2.2.2.1 r)
    simp [Sample.limit,debit,fee,gone,r,premiumRow,rates,HostRule.deletion] at step ⊢
    omega
  case idle =>
    have off : ¬y.onSet := by simp [Sample.onSet,Sample.gone,r]
    obtain ⟨v,h⟩ := ok.1 (by simp [Sample.graph,r])
    simpa [Sample.limit,debit,fee,Sample.gone,r,premiumRow] using
      fit.off y.x v (h.trans (decide_eq_false off))
  case d0 =>
    simpa [Sample.limit,debit,fee,Sample.gone,r,premiumRow] using fit.idle y.d ok.2.2.2.2
  case d1 => simp [Sample.limit,debit,fee,Sample.gone,r,premiumRow]

theorem obstructionByTwo {rule : HostRule} (unit : secondUnit D L z v)
    (live : jointLive n D L U) (paid : hostPaid n D L U a rule) :
    ¬ Columns z v c (atOrder n) a rule 94 35 (-20) l := by
  intro fit
  apply (not_le_of_gt fit.strict)
  refine hostLower live a _ l paid fit.pair (c.target z v) ?_
  have le := unit.paid c U
  refine le_trans (add_le_add le_rfl le) ?_
  rw [← At178.ws_plus]
  apply Seven.ws_mono
  intro u hu
  apply row fit _ (of_decide_eq_true (List.all_eq_true.mp live.1.1.1.2.1.2.1 u hu))
  intro on
  have mem : u ∈ L := by
    have off (i) : u ∉ terminalSide L (tags U) i := by
      intro bad
      unfold Sample.onSet Sample.gone at on
      simp only [terminalSide,List.mem_append,List.mem_map] at bad
      rcases bad with ⟨_,_,rfl⟩|⟨_,_,rfl⟩ <;> simp at on
    simp only [withTags,List.mem_append,off,or_false] at hu
    exact (List.mem_filter.mp hu).1
  exact of_decide_eq_true (List.all_eq_true.mp unit.1.2 u mem) on

theorem secondObstruction {h t X Z : ℕ} {rate price fee tax : ℤ}
    (unit : secondUnit D L z v)
    (profile : jointZ b f h t X Z n D L U w.base.base.base.base.base.base.base.base.base.sharp) :
    ¬ Fits b f h t X Z z v (atOrder n) a w rate price fee tax 94 35 (-20) l c := by
  intro fit
  exact obstructionByTwo unit profile.1.1.live
    (zFunding a w rate price fee tax profile fit.funded) fit.toColumns

#print axioms secondUnit.paid
#print axioms obstructionByTwo
#print axioms secondObstruction
end Erdos151.Cap21.Limit.LiveCell
