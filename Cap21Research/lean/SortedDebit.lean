import SortedBand

/-! Keep the price of the immediate-loss bill in both sides of the dual bound. -/
namespace Erdos151.Cap21.Limit.LiveCell
open Role PairedDual
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open Erdos151.Adaptive.Trial (Tag attached)
open Erdos151.Cap19 (Bounds)
open Erdos151.PriceCheck (Model)
open Erdos151.PriceCheck.Paired (Offer)
open Erdos151.PriceCheck.Paired.Live
open At178 (ws_plus hostSum_eq)
open Seven (ws_mono ws_mul)

variable {n : ℕ} {L : Profile} {U : Entries} {D : ℤ} {a : Offer} {l : Bounds} {r : HostRule}

private theorem sorted_cost_bound (pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ x.width →
      ∀ u, Valid 6 x ((i:ℤ)+j) u →
        (atOrder n).line a.b 35 true i + (atOrder n).line a.b 35 true j +
          r.reward a x ((i:ℤ)+j) u ≤ 2*l.d1 + a.cost x)
    (ok : feasible n D (withTags L (tags U))) (link : attached (stayRows L) (tags U))
    (known : U.all (localOK L)) :
    ws (withTags L (tags U)) (debit n a l) + tally L U (r.reward a) ≤ 0 := by
  rw [account,Seven.split_rows a.cost link]
  simp only [tags,List.map_map,Function.comp_def,tally,← List.sum_map_add]
  have nonpos (xs : List ℤ) (h : ∀ i ∈ xs, i ≤ 0) : xs.sum ≤ 0 := by
    induction xs with
    | nil => exact le_rfl
    | cons i xs ih =>
      rw [List.sum_cons]
      exact add_nonpos (h i (by simp)) (ih fun j hj => h j (by simp [hj]))
  apply nonpos
  intro i hi
  obtain ⟨⟨t,label⟩,mem,rfl⟩ := List.mem_map.mp hi
  have ht : t ∈ tags U := List.mem_map.mpr ⟨(t,label),mem,rfl⟩
  have deg (i : Bool) : t.degree i ≤ 21 := by
    let u : ℕ × Sample := (t.count,⟨d1,⟨0,0,0,0,false⟩,0,0,t.degree i⟩)
    have keep : u ∈ terminalSide L (tags U) i :=
      List.mem_append_right _ (List.mem_map.mpr ⟨t,ht,rfl⟩)
    have all : u ∈ withTags L (tags U) := by
      cases i <;> simp only [withTags,List.mem_append] <;> tauto
    exact (of_decide_eq_true (List.all_eq_true.mp ok.2.1 u all)).2.2.2.2
  have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp link).2 t ht
  have cond := List.all_eq_true.mp known _ mem
  cases e : (stayRows L)[t.index]? with
  | none => rw [e] at h; contradiction
  | some p =>
    obtain ⟨c,x⟩ := p
    rw [e] at h
    have v := of_decide_eq_true h
    simp only [localOK,e,decide_eq_true_eq] at cond
    have pair := pair x v.2.1 t.left t.right (deg false) (deg true) v.2.2.2 label cond.2
    have b := mul_le_mul_of_nonneg_left pair (Int.natCast_nonneg t.count)
    simp only [Seven.charge,e,Option.map_some,Option.getD_some]
    linarith only [b]

set_option maxHeartbeats 1800000 in
theorem sortedLower (h : jointLive n D L U) (a : Offer) (r : HostRule) (l : Bounds) (bill : ℤ)
    (funded : D*r.bonus (atOrder n) ≤ tally L U (r.reward a) +
      ws (withTags L (tags U)) (fun y => (if y.role = last then r.final y.e else 0) +
        (if y.gone then r.overflow y.e else 0)) +
      (a.crossing:ℤ)*(jointSeven L (tags U)).crossing + (a.b.paid:ℤ)*(jointSeven L (tags U)).slack2 - bill)
    (pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ x.width →
      ∀ u, Valid 6 x ((i:ℤ)+j) u →
        (atOrder n).line a.b 35 true i + (atOrder n).line a.b 35 true j +
          r.reward a x ((i:ℤ)+j) u ≤ 2*l.d1 + a.cost x)
    (c : ℤ)
    (upper : ws (withTags L (tags U)) (fun y => y.value n (bid a) +
      ((if y.role = last then r.final y.e else 0) + (if y.gone then r.overflow y.e else 0))) - bill + D*c ≤
      ws (withTags L (tags U)) (fun y => y.limit l + debit n a l y + fee a y)) :
    (atOrder n).target a.b 94 35 (-20) + r.bonus (atOrder n) + c ≤ (atOrder n).total l 94 35 := by
  have joint := h.1.1.1
  have ok := joint.2.1
  have lower := priced_lower ok (bid a)
  have cost := sorted_cost_bound (r:=r) (a:=a) (l:=l) pair ok joint.2.2.1 h.2.1
  have cross : ws (withTags L (tags U)) Sample.crossing = (jointSeven L (tags U)).crossing := by
    rw [hostSum_eq L (tags U) (f := Sample.crossing)
      (by rintro ⟨role,_,_,_,_⟩; cases role <;> simp [Sample.crossing,Sample.gone,Sample.graph])]
    rfl
  have slack : (jointSeven L (tags U)).slack2 =
      ws (withTags L (tags U)) Sample.paid - 2*exteriorMarked L := paid_slack21 joint
  rw [slack,← cross] at funded
  obtain ⟨pos,rows,st,pr,la,id,off,on,_⟩ := ok
  have total : ws (withTags L (tags U)) (fun y => y.limit l) = D*(atOrder n).total l 94 35 := by
    rw [limit_formula,st,pr,la,id,off,on]
    simp only [Model.total,atOrder]
    norm_num
    ring
  rw [ws_plus] at funded
  rw [ws_plus,ws_plus,ws_plus,ws_plus,total,fee_sum] at upper
  apply le_of_mul_le_mul_left _ pos
  change D*(atOrder n).target a.b 94 35 (-20) + (a.b.paid:ℤ)*ws (withTags L (tags U)) Sample.paid +
    (a.crossing:ℤ)*ws (withTags L (tags U)) Sample.crossing ≤ _ at lower
  linarith only [lower,upper,cost,funded]

#print axioms sortedLower
end Erdos151.Cap21.Limit.LiveCell

namespace Erdos151.Cap21.Limit.Sorted
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)
open MaxScreen LiveCell
set_option maxHeartbeats 5000000

open ImmediateFee Erdos151.Adaptive.Immediate

def Charge.invoice (s : Charge) (r : Terms) (y : Sample) :=
  if y.gone then s.tax r y.x else 0

def Charge.refund (s : Charge) (r : Terms) (p : Plan) : ℤ :=
  2*(r.reserve:ℤ)*max 0 ((p.ceiling-(s.second:ℤ)-1)/3)

theorem Charge.minor (s : Charge) (r : Terms) (y : Sample) :
    s.invoice r y ≤ 2*(r.reserve:ℤ)*due (s.second+26) 1 0 y := by
  unfold invoice due tax
  split
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    unfold cut charge need
    split_ifs <;> omega
  · simp

variable {b : Layers.Branch} {f : Fork.Support} {h a X : ℕ} {D : ℤ} {L : Profile}
    {U : Entries} {sharp : Bool} {z : CutRow}

def adjusted (s : Charge) (r : Terms) (p : Plan) (b : Layers.Branch) (h a X : ℕ) : HostRule :=
  {r.rule p with bonus := fun v => (r.adjusted p b h a X).bonus v - s.refund r p}

theorem absorb (s : Charge) (r : Terms) (p : Plan) (ready : r.ready p)
    (hf : p.high = 0 ∨ f.high = true)
    (profile : jointBare b f h a X 177 D L U sharp) (use : p.usable z)
    (debit : r.reserve = 0 ∨ Debit D L U z s.second) :
    let rule := adjusted s r p b h a X
    D*rule.bonus P ≤ tally L U (rule.reward (r.offer p)) +
      ws (withTags L (tags U)) (fun y => (if y.role = Role.last then rule.final y.e else 0) +
        (if y.gone then rule.overflow y.e else 0)) +
      (p.crossing:ℤ)*(jointSeven L (tags U)).crossing + (p.b.paid:ℤ)*(jointSeven L (tags U)).slack2 -
        ws (withTags L (tags U)) (s.invoice r) := by
  have paid := r.funding p ready hf profile
  have pos := profile.1.live.1.1.1.2.1.1
  have adj : (r.adjusted p b h a X).reward (r.reduced p) = (r.rule p).reward (r.offer p) := rfl
  have budget : r.reserve ≤ p.b.paid := by have := ready.2.2; omega
  have bound : ws (withTags L (tags U)) (s.invoice r) ≤ (r.reserve:ℤ)*(jointSeven L (tags U)).slack2
      + D*s.refund r p := by
    rw [At178.hostSum_eq L (tags U) (f:=s.invoice r)
      (by rintro ⟨g,_,_,_,_⟩; cases g <;> simp [Sample.graph,Charge.invoice,Sample.gone])]
    refine le_trans (b:=ws L (fun u => 2*(r.reserve:ℤ)*due (s.second+26) 1 0 u)) (Seven.ws_mono (fun y _ => s.minor r y.2)) ?_
    rw [Seven.ws_mul]
    unfold Charge.refund
    rcases debit with zero|le
    · simp [zero]
    have cap : charge (s.second+26) 1 0 z ≤ max 0 ((p.ceiling-(s.second:ℤ)-1)/3) := by
      have := use.1
      unfold charge need
      omega
    unfold Debit at le
    have term := mul_le_mul_of_nonneg_left (le.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left cap (by positivity)))) (Int.natCast_nonneg r.reserve)
    linarith only [term]
  unfold hostPaid at paid
  rw [adj,show (r.reduced p).b.paid = p.b.paid - r.reserve from rfl,Nat.cast_sub budget] at paid
  change D*((r.adjusted p b h a X).bonus P - s.refund r p) ≤
    tally L U ((r.rule p).reward (r.offer p)) +
    ws (withTags L (tags U)) (fun y => (if y.role = Role.last then (r.adjusted p b h a X).final y.e else 0) +
      (if y.gone then (r.adjusted p b h a X).overflow y.e else 0)) +
    ((r.reduced p).crossing:ℤ)*(jointSeven L (tags U)).crossing +
    (p.b.paid:ℤ)*(jointSeven L (tags U)).slack2 - ws (withTags L (tags U)) (s.invoice r)
  unfold P
  linear_combination paid + bound

#print axioms absorb
end Erdos151.Cap21.Limit.Sorted
