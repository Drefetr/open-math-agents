import HostRule
import Dual21

/-! Interpret the scalar profile rows under any paired offer. Only
    the sample cell is fixed. In particular the cut list is unrestricted. -/
namespace Erdos151.Cap21.Limit.PairedDual
open Role
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Slice)
open Erdos151.PriceCheck.Paired
open Erdos151.PriceCheck (Model)

private theorem onCuts (js : List Slice) (y : Sample) (h : y.onSet) :
    (js.map fun j => j.value (-20) (y.c j.r) (y.t j.r) (y.loss j.r)).sum =
    (js.map fun j => row21 j (-20) y.x (decide (y.role = pre)) y.e y.B).sum := by
  congr 1
  refine List.map_congr_left fun j _ => ?_
  simp only [Sample.c,Sample.t,Sample.loss,h,if_true,Sample.early,row21,
    Bool.and_eq_true,decide_eq_true_eq]
  by_cases e : y.role = pre ∧ j.r ≤ 3*y.e+2*y.B-26 <;> simp [e]

private theorem offCuts (js : List Slice) (y : Sample) (h : ¬y.onSet) :
    (js.map fun j => j.value (-20) (y.c j.r) (y.t j.r) (y.loss j.r)).sum = 0 := by
  have p : y.role ≠ pre := fun e => h (Or.inr (Or.inl e))
  induction js with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons,List.sum_cons,ih]
    simp [Sample.c,Sample.t,Sample.loss,h,p,Erdos151.Cap19.Slice.value]

def bid (a : Offer) : Bid := ⟨a.b,a.crossing⟩

set_option maxHeartbeats 1600000 in
theorem translate (n : ℕ) (a : Offer) (y : Sample) (ok : y.ok) :
    y.value n (bid a) = match y.role with
      | stay => (atOrder n).stay a.b (-20) y.x
      | pre => pick (atOrder n) a (-20) y.x true y.e y.B + a.fee y.x
      | last => pick (atOrder n) a (-20) y.x false y.e y.B + a.fee y.x
      | idle => (atOrder n).host a.b 94 y.x
      | d0 => (atOrder n).line a.b 35 false y.d
      | d1 => (atOrder n).line a.b 35 true y.d := by
  have shift (a : y.onSet) : y.x.live = true := by
    have graph : y.graph := by
      unfold Sample.onSet Sample.gone at a
      rcases a with r|r|r <;> simp [Sample.graph,r]
    exact (ok.1 graph).2.trans (decide_eq_true a)
  simp only [Sample.value,bid]
  cases r : y.role
  case stay =>
    have act : y.onSet := Or.inl r
    rw [onCuts a.b.cuts y act]
    simp [Model.stay,atOrder,model179,Model.cut,Model.width,Model.height,row21,Sample.graph,Sample.gone,Sample.bareFlow,Sample.markFlow,
      Sample.inactive,Sample.z,Sample.paid,Sample.crossing,Sample.f,Sample.g,Sample.h,Sample.root,
      Sample.energy,Sample.reserve,r,shift act,CutRow.activeAt,CutRow.activeCharge]
    all_goals ring
  case pre | last =>
    have act : y.onSet := by simp [Sample.onSet,Sample.gone,r]
    rw [onCuts a.b.cuts y act]
    simp [pick,Model.pick,atOrder,model179,Model.cut,Model.width,Model.height,row21,Sample.graph,Sample.gone,Sample.bareFlow,Sample.markFlow,
      Sample.inactive,Sample.z,Sample.paid,Sample.crossing,Sample.f,Sample.g,Sample.h,Sample.root,
      Sample.energy,Sample.reserve,r,shift act,CutRow.activeAt,CutRow.activeCharge]
    all_goals ring
  case idle =>
    have act : ¬y.onSet := by simp [Sample.onSet,Sample.gone,r]
    have off := (ok.1 (by simp [Sample.graph,r])).2.trans (decide_eq_false act)
    rw [offCuts a.b.cuts y act]
    simp [atOrder,model179,Sample.graph,Sample.gone,Sample.bareFlow,Sample.markFlow,
      Sample.inactive,Sample.z,Sample.paid,Sample.crossing,Sample.f,Sample.g,Sample.h,Sample.root,
      Sample.energy,Sample.reserve,r,off,CutRow.activeAt,CutRow.activeCharge,CutRow.excess]
    all_goals ring
  case d0 | d1 =>
    have act : ¬y.onSet := by simp [Sample.onSet,Sample.gone,r]
    rw [offCuts a.b.cuts y act]
    simp [Sample.graph,Sample.gone,Sample.bareFlow,Sample.markFlow,Sample.inactive,Sample.z,
      Sample.paid,Sample.crossing,Sample.f,Sample.g,Sample.h,Sample.root,Sample.energy,Sample.reserve,
      r,Model.line,atOrder,model179,Nat.sub_sub]
    all_goals ring


def debit (n : ℕ) (a : Offer) (l : Bounds) (y : Sample) : ℤ :=
  if y.role = stay then -a.cost y.x else
  if y.role = d1 then (atOrder n).line a.b 35 true y.d - l.d1 else 0

def fee (a : Offer) (y : Sample) : ℤ := if y.gone then a.fee y.x else 0

theorem host_row {n : ℕ} {a : Offer} {l : Bounds}
    {rates : Live.HostRule} (fit : Live.HostPriced (atOrder n) a rates 94 35 (-20) l) (y : Sample) (ok : y.ok) :
    y.value n (bid a) + ((if y.role = last then rates.final y.e else 0) +
      (if y.gone then rates.overflow y.e else 0)) ≤ y.limit l + debit n a l y + fee a y := by
  rw [translate n a y ok]
  have live (h : y.onSet) : ValidRow y.x ∧ y.x.live = true := by
    have g : y.graph := by
      unfold Sample.onSet Sample.gone at h
      rcases h with r|r|r <;> simp [Sample.graph,r]
    exact ⟨(ok.1 g).1,(ok.1 g).2.trans (decide_eq_true h)⟩
  cases r : y.role
  case stay =>
    obtain ⟨v,on⟩ := live (Or.inl r)
    have h := fit.stay y.x v on
    simp [Sample.limit,debit,fee,Sample.gone,r]
    omega
  case pre | last =>
    have gone : y.gone := by simp [Sample.gone,r]
    obtain ⟨v,on⟩ := live (Or.inr gone)
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 gone
    simp [Sample.limit,debit,fee,gone,r]
    first
    | have step := fit.pre y.x v on _ _ he hx lh ub (ok.2.2.1 r)
      simp [Live.HostRule.deletion] at step
      omega
    | have step := fit.last y.x v on _ _ he hx lh ub (ok.2.2.2.1 r)
      simp [Live.HostRule.deletion] at step
      omega
  case idle =>
    have off : ¬y.onSet := by simp [Sample.onSet,Sample.gone,r]
    obtain ⟨v,h⟩ := ok.1 (by simp [Sample.graph,r])
    simpa [Sample.limit,debit,fee,Sample.gone,r] using fit.off y.x v (h.trans (decide_eq_false off))
  case d0 =>
    simpa [Sample.limit,debit,fee,Sample.gone,r] using fit.idle y.d ok.2.2.2.2
  case d1 =>
    simp [Sample.limit,debit,fee,Sample.gone,r]

theorem priced_row {n : ℕ} {a : Offer} {l : Bounds}
    {rates : Live.Rule} (fit : Live.Priced (atOrder n) a rates 94 35 (-20) l) (y : Sample) (ok : y.ok) :
    y.value n (bid a) + (if y.role = last then rates.final y.e else 0) ≤ y.limit l + debit n a l y + fee a y := by
  simpa [Live.Rule.hostRule] using host_row fit.host y ok

theorem live_row {n : ℕ} {a : Offer} {l : Bounds}
    {rates : Live.Rates} (fit : Live.Fits (atOrder n) a rates 94 35 (-20) l) (y : Sample) (ok : y.ok) :
    y.value n (bid a) + (if y.role = last then rates.final y.e else 0) ≤ y.limit l + debit n a l y + fee a y := by
  exact priced_row (rates:=rates.rule) fit y ok

theorem row_upper {n : ℕ} {a : Offer} {l : Bounds}
    (fit : Fits (atOrder n) a 94 35 (-20) l) (y : Sample) (ok : y.ok) :
    y.value n (bid a) ≤ y.limit l + debit n a l y + fee a y := by
  simpa [Live.Rates.final] using live_row (Live.lift fit) y ok

#print axioms translate
#print axioms host_row
#print axioms live_row
#print axioms row_upper
end Erdos151.Cap21.Limit.PairedDual
