import FirstPrices
import ForkDual

/-! Even a price chosen after seeing the entire first row cannot
    separate a profile containing a full first copy of that row. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role PairedDual
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live (HostRule)
open Erdos151.PriceCheck.Paired.Live.Layers (Branch)
open Erdos151.PriceCheck.Paired.Live.Fork (Support Prices)
open Erdos151.PriceCheck.Paired.Live.First
open Erdos151.Cap19 (Bounds)

variable {b : Branch} {f : Support} {n : ℕ} {D : ℤ} {L : Profile} {U : Entries}
    {z : CutRow} {a : Offer} {w : Prices} {l : Bounds} {c : ℕ}

private theorem row {rule : HostRule} (fit : Columns z c (atOrder n) a rule 94 35 (-20) l)
    (y : Sample) (ok : y.ok) (cap : y.onSet → initial y.x ≤ initial z) :
    let r := rule
    y.value n (bid a) + ((if y.role = last then r.final y.e else 0) +
      (if y.gone then r.overflow y.e else 0)) + (c:ℤ)*firstWeight z y ≤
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
    simp [Sample.limit,debit,fee,Sample.gone,firstWeight,r]
    omega
  case pre =>
    have gone : y.gone := Or.inl r
    obtain ⟨v,on⟩ := live (Or.inr gone)
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 gone
    have step := fit.pre_upper v on (cap (Or.inr gone)) he hx lh ub (ok.2.2.1 r)
    simp [Sample.limit,debit,fee,gone,r,firstWeight,mul_ite,rates,HostRule.deletion] at step ⊢
    omega
  case last =>
    have gone : y.gone := Or.inr r
    obtain ⟨v,on⟩ := live (Or.inr gone)
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 gone
    have step := fit.last y.x v on (cap (Or.inr gone)) _ _ he hx lh ub (ok.2.2.2.1 r)
    simp [Sample.limit,debit,fee,gone,r,firstWeight,rates,HostRule.deletion] at step ⊢
    omega
  case idle =>
    have off : ¬y.onSet := by simp [Sample.onSet,Sample.gone,r]
    obtain ⟨v,h⟩ := ok.1 (by simp [Sample.graph,r])
    simpa [Sample.limit,debit,fee,Sample.gone,r,firstWeight] using
      fit.off y.x v (h.trans (decide_eq_false off))
  case d0 =>
    simpa [Sample.limit,debit,fee,Sample.gone,r,firstWeight] using fit.idle y.d ok.2.2.2.2
  case d1 => simp [Sample.limit,debit,fee,Sample.gone,r,firstWeight]

theorem obstructionByColumns {rule : HostRule} (unit : firstUnit D L z)
    (live : jointLive n D L U) (paid : hostPaid n D L U a rule) :
    ¬ Columns z c (atOrder n) a rule 94 35 (-20) l := by
  intro fit
  apply (not_le_of_gt fit.strict)
  refine hostLower live a _ l paid fit.pair c ?_
  have le : D*(c:ℤ) ≤ ws (withTags L (tags U)) (fun y => (c:ℤ)*firstWeight z y) := by
    rw [Seven.ws_mul,At178.hostSum_eq L (tags U) (f := firstWeight z)
      (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.graph,firstWeight]),mul_comm D]
    exact mul_le_mul_of_nonneg_left unit.1 (Int.natCast_nonneg _)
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
  exact of_decide_eq_true (List.all_eq_true.mp unit.2 u mem) on

theorem firstObstruction (unit : firstUnit D L z)
    (h : jointFork b f n D L U w.base.base.base.base.base.base.base.base.base.sharp) :
    ¬ Fits b f z (atOrder n) a w 94 35 (-20) l c := by
  intro fit
  have live : jointLive n D L U := h.1.1.1.1.1.1.1.1.1.1.1.1.1
  exact obstructionByColumns unit live (forkFunding a w h fit.funded) fit.toColumns

#print axioms obstructionByColumns
#print axioms firstObstruction
end Erdos151.Cap21.Limit.LiveCell
