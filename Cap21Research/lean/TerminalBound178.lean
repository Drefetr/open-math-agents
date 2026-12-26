import JointCuts

/-! A necessary inequality on the host multiplicities alone.
    Each side contributes z(d). After subtracting the respective degree
    terms, three affine bounds suffice for the active rows and two for
    the inactive rows. We verify them on the entire degree interval. -/
namespace Erdos151.Cap21.Limit.At178
open Erdos151.Adaptive.Trial Role Finset
open Erdos151.GeneralLower.PaidDeletion.DirectBand

def activeBound (w : ℤ) := min (-3668) (min (14*w-4024) (24*w-4212))
def idleBound (w : ℤ) := min (-3420) (20*w-3980)

def terminal (g : Role) (d : ℕ) : Sample := ⟨g,⟨0,0,0,0,false⟩,0,0,d⟩

def adj (k : ℤ) (d : ℕ) : ℤ := (terminal d1 (min d 21)).z 178 - k * min d 21

theorem slopes (d : ℕ) :
    adj 122 d ≤ -1834 ∧ adj 122 d ≤ 14*(d:ℤ)-2012 ∧ adj 122 d ≤ 24*(d:ℤ)-2106 ∧
    adj 114 d ≤ -1710 ∧ adj 114 d ≤ 20*(d:ℤ)-1990 := by
  have tab : (List.range 22).all (fun i => decide (
      adj 122 i ≤ -1834 ∧ adj 122 i ≤ 14*(i:ℤ)-2012 ∧ adj 122 i ≤ 24*(i:ℤ)-2106 ∧
      adj 114 i ≤ -1710 ∧ adj 114 i ≤ 20*(i:ℤ)-1990)) = true := by decide +kernel
  have h := of_decide_eq_true ((List.all_eq_true.mp tab) (min d 21)
    (List.mem_range.mpr (by omega)))
  simp only [adj,min_assoc,min_self] at h ⊢
  omega

theorem activePair {l r : ℕ} {w : ℤ} (ok : (l : ℤ)+r ≤ w) :
    adj 122 l + adj 122 r ≤ activeBound w := by
  have := slopes l
  have := slopes r
  unfold activeBound
  omega

def bonus (g : Role) (y : Sample) : ℤ :=
  if y.role = g then
    if g = stay then activeBound y.x.width else idleBound y.x.width
  else 0

def correction (y : Sample) : ℤ :=
  if y.role = d1 then adj 122 y.d else if y.role = d0 then adj 114 y.d else 0

def base (y : Sample) : ℤ := if y.graph then 122*y.paid - 8*y.inactive else 0
def score (y : Sample) : ℤ := base y + (bonus stay y + bonus idle y)

theorem ws_plus (P : Profile) (f g : Sample → ℤ) :
    ws P (fun y => f y + g y) = ws P f + ws P g := by
  induction P with
  | nil => simp [ws]
  | cons a P ih =>
    simp only [ws,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem ws_scale (P : Profile) (f : Sample → ℤ) (k : ℤ) :
    ws P (fun y => k*f y) = k*ws P f := by
  induction P with
  | nil => simp [ws]
  | cons a P ih =>
    simp only [ws,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    ring

private theorem ws_le {P : Profile} {f g : Sample → ℤ}
    (h : ∀ a ∈ P, f a.2 ≤ g a.2) : ws P f ≤ ws P g := by
  induction P with
  | nil => exact le_rfl
  | cons a P ih =>
    exact add_le_add (mul_le_mul_of_nonneg_left (h a (by simp)) (Int.natCast_nonneg _))
      (ih fun b hb => h b (by simp [hb]))

private theorem raw {y : Sample} (ok : y.ok) :
    y.z 178 + (122*y.paid + (-8)*y.inactive) ≤ base y + correction y := by
  have h := ok.2.2.2.2
  by_cases g : y.graph
  · have hg := g
    unfold Sample.graph at hg
    simp [Sample.z,base,g,correction,hg.1,hg.2]
  · rcases y with ⟨r,x,e,B,d⟩
    simp only at h
    cases r <;> simp [Sample.graph] at g
    all_goals
      simp [Sample.z,Sample.paid,Sample.inactive,Sample.graph,Sample.gone,
        base,correction,adj,terminal,min_eq_left h]
      <;> omega

theorem ws_append (L K : Profile) (f : Sample → ℤ) :
    ws (L ++ K) f = ws L f + ws K f := by simp [ws]

theorem onlyHosts {P : Profile} {f : Sample → ℤ}
    (h : ∀ y, ¬y.graph → f y = 0) :
    ws P f = ws (P.filter fun a => decide a.2.graph) f := by
  induction P with
  | nil => rfl
  | cons a P ih =>
    by_cases e : a.2.graph <;> simp [ws,e] at ih ⊢
    · exact ih
    · rw [h _ e,ih]; simp


theorem hostSum_eq (L : Profile) (tags : List Tag) {f : Sample → ℤ}
    (h : ∀ y, ¬y.graph → f y = 0) :
    ws (withTags L tags) f = ws L f := by
  have none (i : Bool) : ws (terminalSide L tags i) f = 0 := by
    rw [onlyHosts h]
    simp [terminalSide,List.filter_map,Function.comp_def,Sample.graph,ws]
  rw [withTags,ws_append,ws_append,none,none,add_zero,add_zero,← onlyHosts h]

#print axioms slopes

private theorem paired {m : Marginals} (ok : m.Matched) :
    m.tags (adj 122) ≤ m.hosts (fun x => activeBound x.width) := by
  obtain ⟨ι,S,x,d,w,D,pos,fit,left,right⟩ := ok
  apply le_of_mul_le_mul_left _ pos
  rw [left,right]
  exact sum_le_sum fun i hi =>
    mul_le_mul_of_nonneg_left (activePair (fit i hi)) (Int.natCast_nonneg _)

private theorem host_eval (rows : List (ℕ × CutRow)) (tags : List Tag) (f : CutRow → ℤ) :
    (jointRows rows tags).hosts f = (rows.map fun a => (a.1:ℤ) * f a.2).sum := by
  change (∑ j ∈ range rows.length,
    (((rows[j]?.map Prod.fst).getD 0 : ℕ) : ℤ) *
      f ((rows[j]?.map Prod.snd).getD ⟨0,0,0,0,false⟩)) = _
  have eq := List.map_ofFn (f := rows.get) (g := fun a => (a.1:ℤ) * f a.2)
  rw [List.ofFn_get] at eq
  rw [sum_range,eq,List.sum_ofFn]
  apply sum_congr rfl
  intro i _
  rw [List.getElem?_eq_getElem i.isLt]
  rfl

private theorem active_eval (L : Profile) (tags : List Tag) :
    (jointMargins L tags).hosts (fun x => activeBound x.width) = ws L (bonus stay) := by
  rw [jointMargins,host_eval]
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases e : a.2.role = stay <;> simp [ws,bonus,e] at ih ⊢ <;> exact ih

def offCost (L : Profile) :=
  ((L.filter fun a => decide (a.2.role = idle)).map fun a => (a.1:ℤ)*adj 114 a.2.d).sum

private theorem idle_eval {L : Profile} (ok : assigned L) :
    offCost L + offCost L ≤ ws L (bonus idle) := by
  induction L with
  | nil => exact le_rfl
  | cons a L ih =>
    rw [assigned,List.all_cons,Bool.and_eq_true] at ok
    have t := ih ok.2
    by_cases e : a.2.role = idle
    · have w := ((of_decide_eq_true ok.1).2.2 e).2
      have := slopes a.2.d
      have u : adj 114 a.2.d + adj 114 a.2.d ≤ idleBound a.2.x.width := by
        unfold idleBound
        omega
      have p := mul_le_mul_of_nonneg_left u (Int.natCast_nonneg a.1)
      rw [mul_add] at p
      simp [offCost,ws,bonus,e] at t ⊢
      omega
    · simpa [offCost,ws,bonus,e] using t

private theorem cost_eval (L : Profile) (tags : List Tag) :
    ws (withTags L tags) correction =
      (jointMargins L tags).tags (adj 122) + (offCost L + offCost L) := by
  have none : ws (L.filter fun a => decide a.2.graph) correction = 0 := by
    induction L with
    | nil => rfl
    | cons a L ih =>
      by_cases g : a.2.graph
      · have z : correction a.2 = 0 := by simp [correction,g.1,g.2]
        simp [ws,g,z] at ih ⊢
        exact ih
      · simpa [g] using ih
  rw [withTags,ws_append,ws_append,none,zero_add]
  have eq (i : Bool) : ws (terminalSide L tags i) correction =
      offCost L + ∑ j : Fin tags.length, ((tags.get j).count:ℤ)*adj 122 ((tags.get j).degree i) := by
    have er := List.map_ofFn (f := tags.get) (g := fun a => (a.count:ℤ)*adj 122 (a.degree i))
    simp only [List.ofFn_get,Function.comp_def] at er
    rw [← List.sum_ofFn,← er]
    simp [terminalSide,ws,offCost,correction,Function.comp_def]
  rw [eq,eq]
  simp only [jointMargins,jointRows,Tag.degree,Bool.false_eq_true,if_false,if_true,
    mul_add,sum_add_distrib]
  ring

/-- Neither parity nor an initial maximum hypothesis is needed. -/
theorem score_nonneg {L : Profile} {tags : List Tag}
    (off : assigned L) (fit : feasible 178 1 (withTags L tags))
    (linked : attached ((L.filter fun a => decide (a.2.role = stay)).map fun a =>
        (a.1,a.2.x)) tags) : 0 ≤ ws L score := by
  obtain ⟨_,ok,_,_,_,_,_,_,_,_,hi,hz,hp,_⟩ := fit
  have active := paired (attached_matched linked)
  change (jointMargins L tags).tags (adj 122) ≤ (jointMargins L tags).hosts _ at active
  rw [active_eval] at active
  have bound := add_le_add active (idle_eval off)
  rw [← cost_eval] at bound
  have comp : ws (withTags L tags) (fun y => y.z 178 + (122*y.paid + (-8)*y.inactive)) ≤
      ws (withTags L tags) (fun y => base y + correction y) :=
    ws_le fun a ha => raw (of_decide_eq_true ((List.all_eq_true.mp ok) a ha))
  rw [ws_plus,ws_plus,ws_scale,ws_scale,hi,ws_plus,hostSum_eq L tags
    (f := base) (by intro y hy; simp [base,hy])] at comp
  unfold score
  rw [ws_plus,ws_plus]
  omega

#print axioms score_nonneg
end Erdos151.Cap21.Limit.At178
