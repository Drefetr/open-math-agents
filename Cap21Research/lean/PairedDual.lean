import PairedRows
import SevenPairs178

/-! A joint profile paying the seven-neighbour deficit defeats every
    offer, even when the survivor cost is an arbitrary function. -/
namespace Erdos151.Cap21.Limit.PairedDual
open Role
open Erdos151.Adaptive.Trial (Tag attached bareGap tagCost)
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Bounds Slice)
open Erdos151.PriceCheck.Paired
open Erdos151.PriceCheck (Model)

open At178 (ws_append ws_plus hostSum_eq)
open Seven (ws_mono ws_mul)

variable {n : ℕ} {L : Profile} {tags : List Tag} {D : ℤ} {a : Offer} {l : Bounds}

private theorem account (n : ℕ) (a : Offer) (l : Bounds) (L : Profile) (tags : List Tag) :
    ws (withTags L tags) (debit n a l) =
      ((stayRows L).map fun p => (p.1:ℤ) * -a.cost p.2).sum +
      (tags.map fun t => (t.count:ℤ) * (((atOrder n).line a.b 35 true t.left - l.d1) +
        ((atOrder n).line a.b 35 true t.right - l.d1))).sum := by
  have host : ws (L.filter fun t => decide t.2.graph) (debit n a l) =
      ((stayRows L).map fun p => (p.1:ℤ) * -a.cost p.2).sum := by
    induction L with
    | nil => rfl
    | cons u L ih =>
      obtain ⟨c,⟨r,x,e,B,d⟩⟩ := u
      cases r <;> simp [stayRows,Sample.graph,ws,debit] at ih ⊢ <;> exact ih
  rw [withTags,ws_append,ws_append,host]
  simp [terminalSide,Function.comp_def,ws,debit,Tag.degree,mul_add,List.sum_map_add,add_assoc]

private theorem cost_bound (fit : Fits (atOrder n) a 94 35 (-20) l)
    (ok : feasible n D (withTags L tags)) (link : attached (stayRows L) tags) :
    ws (withTags L tags) (debit n a l) ≤ (a.penalty:ℤ)*(jointSeven L tags).bare := by
  rw [account,Seven.split_rows a.cost link,← List.sum_map_add]
  change _ ≤ (a.penalty:ℤ) * (tags.map (tagCost (stayRows L) bareGap)).sum
  rw [← List.sum_map_mul_left]
  refine List.sum_le_sum fun t ht => ?_
  have deg (i : Bool) : t.degree i ≤ 21 := by
    let u : ℕ × Sample := (t.count,⟨d1,⟨0,0,0,0,false⟩,0,0,t.degree i⟩)
    have mem : u ∈ terminalSide L tags i :=
      List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have all : u ∈ withTags L tags := by
      cases i <;> simp only [withTags,List.mem_append] <;> tauto
    exact (of_decide_eq_true (List.all_eq_true.mp ok.2.1 u all)).2.2.2.2
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp link).2 t ht
  cases e : (stayRows L)[t.index]? with
  | none => rw [e] at h; contradiction
  | some p =>
    obtain ⟨c,x⟩ := p
    rw [e] at h
    have v := of_decide_eq_true h
    have pair := fit.pair x v.2.1 t.left t.right (deg false) (deg true) v.2.2.2
    have b := mul_le_mul_of_nonneg_left pair (Int.natCast_nonneg t.count)
    simp only [Seven.charge,e,Option.map_some,Option.getD_some,tagCost]
    linarith only [b]

private theorem fee_sum (a : Offer) (L : Profile) (tags : List Tag) :
    ws (withTags L tags) (fee a) = 2*(a.b.paid:ℤ)*exteriorMarked L := by
  rw [hostSum_eq L tags (f := fee a)
    (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [fee,Sample.gone,Sample.graph])]
  simp only [exteriorMarked,← ws_mul]
  congr 1
  funext y
  simp [fee,Offer.fee,mul_ite]

set_option maxHeartbeats 1200000 in
theorem obstruction (h : jointWithSeven n D L tags) (a : Offer) (l : Bounds) :
    ¬ Fits (atOrder n) a 94 35 (-20) l := by
  intro fit
  have joint := h.1.1
  have ok := joint.2.1
  have lower := priced_lower ok (bid a)
  have cost := cost_bound fit ok joint.2.2.1
  have cross : ws (withTags L tags) Sample.crossing = (jointSeven L tags).crossing := by
    rw [hostSum_eq L tags (f := Sample.crossing)
      (by rintro ⟨r,_,_,_,_⟩; cases r <;> simp [Sample.crossing,Sample.gone,Sample.graph])]
    rfl
  have slack : (jointSeven L tags).slack2 =
      ws (withTags L tags) Sample.paid - 2*exteriorMarked L := paid_slack21 joint
  have gap := h.2.2.1
  rw [slack,← cross] at gap
  have nn := (edge_paid21 joint).mp h.1.2
  obtain ⟨pos,rows,st,pr,la,id,off,on,_,_,_,_,_,x,_⟩ := ok
  have funded := fund fit.funded (sub_nonneg.mpr nn) x gap
  have upper : ws (withTags L tags) (fun y => y.value n (bid a)) ≤
      ws (withTags L tags) (fun y => y.limit l + debit n a l y + fee a y) :=
    ws_mono fun u hu => row_upper fit _ (of_decide_eq_true (List.all_eq_true.mp rows u hu))
  have total : ws (withTags L tags) (fun y => y.limit l) = D*(atOrder n).total l 94 35 := by
    rw [limit_formula,st,pr,la,id,off,on]
    simp only [Model.total,atOrder]
    norm_num
    ring
  rw [ws_plus,ws_plus,total,fee_sum] at upper
  have strict := mul_lt_mul_of_pos_left fit.strict pos
  change D*(atOrder n).target a.b 94 35 (-20) + (a.b.paid:ℤ)*ws (withTags L tags) Sample.paid +
    (a.crossing:ℤ)*ws (withTags L tags) Sample.crossing ≤ _ at lower
  omega

#print axioms obstruction
end Erdos151.Cap21.Limit.PairedDual
