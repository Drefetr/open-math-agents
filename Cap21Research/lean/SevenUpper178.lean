import SevenColumns178
import SevenPairs178

/-! Interpret the column checks for arbitrary valid samples. The
    terminal rows enter separately, with both tagged degrees charged
    to the indexed survivor. -/
namespace Erdos151.Cap21.Limit.Seven
open Role Erdos151.Cap21.Replay
open Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.Cap19 (Slice Bounds)
open At178 (adj terminal ws_plus)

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

set_option maxHeartbeats 1200000 in
private theorem translate (b : Bid) (y : Sample) (ok : y.ok) :
    y.value 178 b = match y.role with
      | stay => b.surv (-20) y.x + 4*(b.f:ℤ)
      | pre => b.selected (-20) y.x true y.e y.B + 4*(b.f:ℤ)
      | last => b.selected (-20) y.x false y.e y.B + 4*(b.f:ℤ)
      | idle => b.off 94 y.x
      | d0 => (b.z:ℤ)*(terminal d1 y.d).z 178 - (b.paid:ℤ)*y.d - b.inactive*y.d
      | d1 => (b.z:ℤ)*(terminal d1 y.d).z 178 - (b.paid:ℤ)*y.d := by
  have shift (a : y.onSet) : y.x.live = true := by
    have graph : y.graph := by
      unfold Sample.onSet Sample.gone at a
      rcases a with r|r|r <;> simp [Sample.graph,r]
    exact (ok.1 graph).2.trans (decide_eq_true a)
  unfold Sample.value
  cases r : y.role
  case stay =>
    have a : y.onSet := Or.inl r
    rw [onCuts b.cuts y a]
    have same (j : Slice) : row21 j (-20) y.x false y.e y.B = row21 j (-20) y.x false 0 0 :=
      by simp [row21]
    simp [Bid.surv,Bid.host,hostBase,Sample.graph,Sample.gone,Sample.bareFlow,Sample.markFlow,
      Sample.inactive,Sample.z,Sample.paid,Sample.crossing,Sample.f,Sample.g,Sample.h,Sample.root,
      Sample.energy,Sample.reserve,r,shift a,CutRow.activeAt,CutRow.activeCharge,same]
    ring
  case pre | last =>
    have a : y.onSet := by simp [Sample.onSet,Sample.gone,r]
    rw [onCuts b.cuts y a]
    simp [Bid.selected,Bid.host,hostBase,Sample.graph,Sample.gone,Sample.bareFlow,Sample.markFlow,
      Sample.inactive,Sample.z,Sample.paid,Sample.crossing,Sample.f,Sample.g,Sample.h,Sample.root,
      Sample.energy,Sample.reserve,r,shift a,CutRow.activeAt,CutRow.activeCharge]
    ring
  case idle =>
    have a : ¬y.onSet := by simp [Sample.onSet,Sample.gone,r]
    have off := (ok.1 (by simp [Sample.graph,r])).2.trans (decide_eq_false a)
    rw [offCuts b.cuts y a]
    simp [Bid.off,Bid.host,hostBase,Sample.graph,Sample.gone,Sample.bareFlow,Sample.markFlow,
      Sample.inactive,Sample.z,Sample.paid,Sample.crossing,Sample.f,Sample.g,Sample.h,Sample.root,
      Sample.energy,Sample.reserve,r,off,CutRow.activeAt,CutRow.activeCharge,CutRow.excess]
    ring
  case d0 | d1 =>
    have a : ¬y.onSet := by simp [Sample.onSet,Sample.gone,r]
    rw [offCuts b.cuts y a]
    simp [Sample.graph,Sample.gone,Sample.bareFlow,Sample.markFlow,Sample.inactive,Sample.z,
      Sample.paid,Sample.crossing,Sample.f,Sample.g,Sample.h,Sample.root,Sample.energy,Sample.reserve,
      r,terminal]
    all_goals ring

def bounds : Bounds := ⟨269554,277817,431181,330934,-171000,0⟩

theorem row_upper (y : Sample) (ok : y.ok) :
    value y ≤ y.limit bounds + debit y := by
  rw [value,translate weights y ok]
  have deg := ok.2.2.2.2
  have tog (a : y.onSet) : ValidRow y.x ∧ y.x.live = true := by
    have g : y.graph := by
      unfold Sample.onSet Sample.gone at a
      rcases a with r|r|r <;> simp [Sample.graph,r]
    exact ⟨(ok.1 g).1,(ok.1 g).2.trans (decide_eq_true a)⟩
  cases r : y.role
  case stay =>
    obtain ⟨v,on⟩ := tog (Or.inl r)
    have q := v.2.2.2.2 on
    have h := (live checked y.x v on 0 y.x.h le_rfl
      (by simp [CutRow.excess,on]; omega) le_rfl (by exact_mod_cast Nat.sub_le _ _)).1
    simp [Sample.limit,bounds,debit,r]
    have f : (weights.f:ℤ) = 855 := rfl
    omega
  case pre | last =>
    have gone : y.gone := by simp [Sample.gone,r]
    obtain ⟨v,on⟩ := tog (Or.inr gone)
    obtain ⟨he,hx,lh,ub⟩ := ok.2.1 gone
    have h := live checked y.x v on y.e y.B he hx lh ub
    simp [Sample.limit,bounds,debit,r]
    have f : (weights.f:ℤ) = 855 := rfl
    first
    | have := h.2.1 (ok.2.2.1 r); omega
    | have := h.2.2 (ok.2.2.2.1 r); omega
  case idle =>
    have a : ¬y.onSet := by simp [Sample.onSet,Sample.gone,r]
    obtain ⟨v,h⟩ := ok.1 (by simp [Sample.graph,r])
    simpa [Sample.limit,bounds,debit,r] using idle_ok checked.idle y.x v (h.trans (decide_eq_false a))
  case d0 | d1 =>
    have h := lines y.d deg
    simp only [adj,min_eq_left deg] at h
    simp [Sample.limit,bounds,debit,r,weights]
    omega

private theorem total_limit (L : Profile) (l : Bounds) :
    ws L (fun y => y.limit l) =
      l.stay*count L stay + l.pre*count L pre + l.last*count L last +
      l.idle*count L idle + l.d0*count L d0 + l.d1*count L d1 := by
  simp only [count,← ws_mul,← ws_plus]
  congr 1
  funext y
  cases e : y.role <;> simp [Sample.limit,e]

theorem upper {L : Profile} {tags : List Erdos151.Adaptive.Trial.Tag} {D : ℤ}
    (ok : feasible 178 D (withTags L tags))
    (link : Erdos151.Adaptive.Trial.attached (stayRows L) tags) :
    ws (withTags L tags) value ≤ 24859364*D + 3600*(jointSeven L tags).bare := by
  obtain ⟨_,rows,s,p,l,i,u,v,_⟩ := ok
  have high : ws (withTags L tags) value ≤
      ws (withTags L tags) (fun y => y.limit bounds + debit y) :=
    ws_mono fun a ha => row_upper _ (of_decide_eq_true (List.all_eq_true.mp rows a ha))
  rw [ws_plus,total_limit,s,p,l,i,u,v] at high
  refine high.trans (add_le_add ?_ (attached_debit link))
  norm_num [bounds]
  omega

#print axioms row_upper
#print axioms upper
end Erdos151.Cap21.Limit.Seven
