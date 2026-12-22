import order67_lean.master.CnfEdge37
import order67_lean.master.WideHull38

/-! Check a single orientation of each unordered pair. All linear
coefficients are summed before the pairwise comparisons begin. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Wide
open PurePrices Conflict37
private def thin (s : Line) : Prop :=
    s.c.base.b < 6 → 0 ≤ s.c.base.lowRate ∧ s.c.base.root = 0 ∧ s.c.base.clip = 0 ∧
    s.c.base.priv.isEmpty = true ∧ s.c.rates.isEmpty = true ∧
    s.r.pin = 0 ∧ s.r.port = 0 ∧ s.r.conflict = 0 ∧ s.r.dom = 0 ∧ s.r.g = 0 ∧ s.r.q = 0

private instance (s : Line) : Decidable (thin s) := by unfold thin; infer_instance

private theorem low_cost (s t : Line) (ok : thin s) (lo : s.c.base.b < 6) :
    arc s t = -(if 6 ≤ t.c.base.b then s.c.base.highRate else s.c.base.lowRate) := by
  obtain ⟨_,a,b,c,d,e,f,g,h,i,j⟩ := ok lo
  have m := List.isEmpty_iff.mp c
  have n := List.isEmpty_iff.mp d
  simp [arc,cost,Spend34.Sloped.cost,charge,transfer,a,b,m,n,e,f,g,h,i,j]

private def shortRate (n u v o : Nat) (r : Rate) (b t : Nat) (e w lim : Int) : Bool :=
  (if b = 11 ∨ b = 12 then compactOptions n u v o r b t e w lim
    else decide (r.pin = 0 ∧ r.port = 0 ∧ r.conflict = 0 ∧ r.fill = 0 ∧ r.g = 0 ∧ r.q = 0)) &&
  decide (r.dom = 0 ∨ 6 ≤ b) && decide (r.g = 0 ∨ t < b)

private theorem safeRate (n u v o : Nat) (r : Rate) (b t : Nat) (e w lim : Int)
    (ok : shortRate n u v o r b t e w lim = true) : allowedRate n u v o r b t e w lim = true := by
  simp only [shortRate,allowedRate,Bool.and_eq_true] at ok ⊢
  refine ⟨⟨?_,ok.1.2⟩,ok.2⟩
  split
  · next yes => exact expandOptions (by simpa only [if_pos yes] using ok.1.1)
  · next no => simpa only [if_neg no] using ok.1.1

private def shortEntry (n m : Nat) (P : Prices) (q z u v o : Nat) (g e w lim : Int) (s : Line) : Bool :=
  let r := s.c.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.c.rates.all fun i => decide (allowed 1 r i)) &&
  shortRate n u v o s.r r.b r.t e w lim &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int)) + (z:Int)*((r.b:Int)-r.t)) +
    g*((r.d:Int)+r.b) + value m 1 1 w r + (s.c.rates.map (vertex n e w r)).sum +
    bonus n s.r r.b r.t + income u v o r.b r.t r.d ≤ 0)

private theorem safeEntry (n m : Nat) (P : Prices) (q z u v o : Nat) (g e w lim : Int) (s : Line)
    (ok : shortEntry n m P q z u v o g e w lim s = true) : entry n m P q z u v o g e w lim s = true := by
  simp only [shortEntry,entry,Bool.and_eq_true] at ok ⊢
  exact ⟨⟨ok.1.1,safeRate n u v o _ _ _ _ _ _ ok.1.2⟩,ok.2⟩


private def raw (s : Line) : Affine.Raw :=
  ⟨s.c,s.r.pin,s.r.port,s.r.conflict,s.r.dom,0⟩

private def quickArc (s t : Line) : Int :=
  let b := t.c.base
  let x := (b.b:Int)-b.t
  let gap := if 6 ≤ b.b then 24 else 18+(13-(b.d:Int))
  let fee := if 6 ≤ b.b then 0 else
    (s.r.q:Int)*(-((12-(hcap b.b b.d-1)+x)/4)) - (s.r.conflict:Int)
  Affine.arc (Affine.data (raw s)) (Affine.data (raw t)) +
    (s.r.g:Int)*(gap-(b.b:Int)-b.d) + fee

private theorem quick_eq (s t : Line) (ht : t.c.base.t ≤ t.c.base.b) :
    arc s t = quickArc s t := by
  unfold quickArc
  rw [← Affine.correct (raw s) (raw t) ht]
  by_cases h : 6 ≤ t.c.base.b
  · simp [Affine.price,arc,transfer,raw,h,cost]
    omega
  · simp [Affine.price,arc,transfer,raw,h,cost]
    grind

private def check (s t : Line) : Bool :=
  if s.c.base.b < 6 then
    if t.c.base.b < 6 then true else
      decide (quickArc t s ≤ s.c.base.highRate)
  else decide (quickArc s t +
    quickArc t s ≤ 0)

private def triangle : List Line → Bool
  | [] => true
  | s::ss => (s::ss).all (check s) && triangle ss

private def fits (s : Line) : Prop := thin s ∧ s.c.base.t ≤ s.c.base.b
private instance (s : Line) : Decidable (fits s) := by unfold fits thin; infer_instance

private theorem good (s t : Line) (a : fits s) (b : fits t) (ok : check s t = true) :
    arc s t + arc t s ≤ 0 := by
  have st : arc s t = quickArc s t :=
    quick_eq s t b.2
  have ts : arc t s = quickArc t s :=
    quick_eq t s a.2
  unfold check at ok
  split at ok
  · next lo =>
    rw [low_cost s t a.1 lo]
    split at ok
    · next sm =>
      rw [low_cost t s b.1 sm,if_neg (Nat.not_le_of_gt sm),if_neg (Nat.not_le_of_gt lo)]
      have := (a.1 lo).1
      have := (b.1 sm).1
      omega
    rw [if_pos (show 6 ≤ t.c.base.b by omega)]
    have := of_decide_eq_true ok
    omega
  rw [st,ts]
  exact of_decide_eq_true ok

private theorem triangle_sound (ls : List Line) (ok : triangle ls = true)
    (a : ∀ s ∈ ls, fits s) :
    ∀ s ∈ ls, ∀ t ∈ ls, arc s t + arc t s ≤ 0 := by
  induction ls with
  | nil => simp
  | cons s ss ih =>
    rw [triangle,Bool.and_eq_true,List.all_eq_true] at ok
    have e (t) (m : t ∈ s::ss) := good s t (a s (.head _)) (a t m) (ok.1 t m)
    intro u i t j
    rcases List.mem_cons.mp i with rfl|i1
    · exact e _ j
    rcases List.mem_cons.mp j with rfl|j1
    · rw [Int.add_comm]
      exact e _ (.tail _ i1)
    exact ih ok.2 (fun v m => a v (.tail _ m)) _ i1 _ j1

def packed (n m : Nat) (P : Prices) (ls : List Line) (q z u v o : Nat) (g : Int) (e w d lim target : Int) : Bool :=
  decide (0 < (n:Int)*P.a + (m:Int)*P.h + P.m*(8*(n:Int)+e) + ((P.w:Int)+g)*w +
    (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (shortEntry n m P q z u v o g e w lim) &&
  ls.all (fun s => decide (fits s)) && triangle ls

theorem certify (n m : Nat) (P : Prices) (ls : List Line) (q z u v o : Nat) (g : Int) (e w d lim target : Int)
    (ok : packed n m P ls q z u v o g e w d lim target = true) :
    Accepts n m e w d lim target := by
  simp only [packed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨P,ls,q,z,u,v,o,g,?_⟩
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  refine ⟨⟨ok.1.1.1,?_⟩,triangle_sound ls ok.2 ok.1.2⟩
  intro s hs
  exact safeEntry n m P q z u v o g e w lim s (ok.1.1.2 s hs)

end Erdos151.Order67.Master.Spend38.Sloped.Wide
