import PairedDual
import LiveProfiles

/-! Every feasible labelled profile at the cell bounds all live prices.
    The individual loss labels disappear only after the pair inequality
    has been applied to both degrees on the original host. -/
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

private theorem cost_bound (pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ x.width →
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

private theorem final_sum (r : Rates) (L : Profile) (ts : List Tag) (lasts : count (withTags L ts) last = D) :
    ws (withTags L ts) (fun y => if y.role = last then r.final y.e else 0) =
      (r.energy:ℤ)*lastExtra L + r.contact*(8*D+lastExtra L) := by
  have ho := hostSum_eq L ts (f := fun y => if y.role = last then y.e else 0)
    (by rintro ⟨role,_,_,_,_⟩; cases role <;> simp [Sample.graph])
  unfold lastExtra
  rw [← lasts,← ho,count,mul_add,← mul_assoc]
  simp only [← ws_mul,← ws_plus]
  congr 1
  funext y
  split <;> simp [Rates.final]; ring

private theorem expand (a : Offer) (r : Rates) (L : Profile) (U : Entries) :
    tally L U (reward a r) =
      (r.count:ℤ) * tally L U (fun _ _ u => u.onSet) +
      (r.energy:ℤ) * tally L U (fun _ _ u => u.extra) -
      r.contact * tally L U (fun _ _ u => u.link) -
      (a.crossing:ℤ) * tally L U (fun _ _ u => u.loss) -
      2*(a.b.paid:ℤ) * tally L U (fun x d u => gap x d u.loss) := by
  induction U with
  | nil => simp [tally]
  | cons u us ih =>
    simp only [tally,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    cases e : (stayRows L)[u.1.index]? <;> simp [reward]; ring

set_option maxHeartbeats 1800000 in
theorem hostLower (h : jointLive n D L U) (a : Offer) (r : HostRule) (l : Bounds)
    (funded : D*r.bonus (atOrder n) ≤ tally L U (r.reward a) +
      ws (withTags L (tags U)) (fun y => (if y.role = last then r.final y.e else 0) +
        (if y.gone then r.overflow y.e else 0)) +
      (a.crossing:ℤ)*(jointSeven L (tags U)).crossing + (a.b.paid:ℤ)*(jointSeven L (tags U)).slack2)
    (pair : ∀ x : CutRow, x.live = true → ∀ i j : ℕ, i ≤ 21 → j ≤ 21 → (i:ℤ)+j ≤ x.width →
      ∀ u, Valid 6 x ((i:ℤ)+j) u →
        (atOrder n).line a.b 35 true i + (atOrder n).line a.b 35 true j +
          r.reward a x ((i:ℤ)+j) u ≤ 2*l.d1 + a.cost x)
    (c : ℤ)
    (upper : ws (withTags L (tags U)) (fun y => y.value n (bid a) +
      ((if y.role = last then r.final y.e else 0) + (if y.gone then r.overflow y.e else 0))) + D*c ≤
      ws (withTags L (tags U)) (fun y => y.limit l + debit n a l y + fee a y)) :
    (atOrder n).target a.b 94 35 (-20) + r.bonus (atOrder n) + c ≤ (atOrder n).total l 94 35 := by
  have joint := h.1.1.1
  have ok := joint.2.1
  have lower := priced_lower ok (bid a)
  have cost := cost_bound (r:=r) (a:=a) (l:=l) pair ok joint.2.2.1 h.2.1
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

set_option maxHeartbeats 1800000 in
theorem obstructionHost (h : jointLive n D L U) (a : Offer) (r : HostRule) (l : Bounds)
    (funded : D*r.bonus (atOrder n) ≤ tally L U (r.reward a) +
      ws (withTags L (tags U)) (fun y => (if y.role = last then r.final y.e else 0) +
        (if y.gone then r.overflow y.e else 0)) +
      (a.crossing:ℤ)*(jointSeven L (tags U)).crossing + (a.b.paid:ℤ)*(jointSeven L (tags U)).slack2) :
    ¬ HostPriced (atOrder n) a r 94 35 (-20) l := by
  intro fit
  have rows := h.1.1.1.2.1.2.1
  have le := hostLower h a r l funded fit.pair 0 (by
    rw [mul_zero,add_zero]
    exact ws_mono fun u hu => host_row fit _ (of_decide_eq_true (List.all_eq_true.mp rows u hu)))
  exact (not_lt_of_ge (by rwa [add_zero] at le)) fit.strict

set_option maxHeartbeats 1800000 in
theorem obstructionBy (h : jointLive n D L U) (a : Offer) (r : Rule) (l : Bounds)
    (funded : D*r.bonus (atOrder n) ≤ tally L U (r.reward a) +
      ws (withTags L (tags U)) (fun y => if y.role = last then r.final y.e else 0) +
      (a.crossing:ℤ)*(jointSeven L (tags U)).crossing + (a.b.paid:ℤ)*(jointSeven L (tags U)).slack2) :
    ¬ Priced (atOrder n) a r 94 35 (-20) l := by
  intro fit
  apply obstructionHost h a r.hostRule l _ fit.host
  simpa [Rule.hostRule] using funded

theorem profile_payment (h : jointLive n D L U) (a : Offer) (r : Rates) :
    D*r.bonus (atOrder n) ≤ tally L U (reward a r) +
      ws (withTags L (tags U)) (fun y => if y.role = last then r.final y.e else 0) +
      (a.crossing:ℤ)*(jointSeven L (tags U)).crossing + (a.b.paid:ℤ)*(jointSeven L (tags U)).slack2 := by
  have lasts := h.1.1.1.2.1.2.2.2.2.1
  rw [final_sum r L (tags U) lasts,expand]
  exact payment h.2.2 a r

theorem obstruction (h : jointLive n D L U) (a : Offer) (r : Rates) (l : Bounds) :
    ¬ Fits (atOrder n) a r 94 35 (-20) l :=
  obstructionBy h a r.rule l (profile_payment h a r)

#print axioms hostLower
#print axioms obstructionHost
#print axioms obstructionBy
#print axioms obstruction
end Erdos151.Cap21.Limit.LiveCell
