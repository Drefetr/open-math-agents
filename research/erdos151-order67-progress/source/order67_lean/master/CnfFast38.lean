import order67_lean.master.CnfPrice38

/-! Check one triangle of the symmetric price matrix. On a low
row the only possible cost is the price of a high neighbour. -/
namespace Erdos151.Order67.Master.Spend38.Sloped.Conflict
open PurePrices

private def thin (s : Line) : Prop :=
    s.c.base.b < 6 → 0 ≤ s.c.base.lowRate ∧ s.c.base.root = 0 ∧ s.c.base.clip = 0 ∧
    s.c.base.priv.isEmpty = true ∧ s.c.rates.isEmpty = true ∧
    s.r.pin = 0 ∧ s.r.port = 0 ∧ s.r.conflict = 0 ∧ s.r.dom = 0 ∧ s.r.busy = 0

private instance (s : Line) : Decidable (thin s) := by unfold thin; infer_instance

private theorem low_cost (s t : Line) (ok : thin s) (lo : s.c.base.b < 6) :
    arc s t = -(if 6 ≤ t.c.base.b then s.c.base.highRate else s.c.base.lowRate) := by
  obtain ⟨_,a,b,c,d,e,f,g,h,i⟩ := ok lo
  have m := List.isEmpty_iff.mp c
  have n := List.isEmpty_iff.mp d
  simp [arc,cost,Spend34.Sloped.cost,charge,transfer,a,b,m,n,e,f,g,h,i]

private def test (s t : Line) : Bool :=
  if s.c.base.b < 6 then
    if t.c.base.b < 6 then true else decide (arc t s ≤ s.c.base.highRate)
  else decide (arc s t + arc t s ≤ 0)

private theorem good (s t : Line) (a : thin s) (b : thin t) (ok : test s t = true) :
    arc s t + arc t s ≤ 0 := by
  unfold test at ok
  split at ok
  · next lo =>
    rw [low_cost s t a lo]
    split at ok
    · next sm =>
      rw [low_cost t s b sm,if_neg (Nat.not_le_of_gt sm),if_neg (Nat.not_le_of_gt lo)]
      have := (a lo).1
      have := (b sm).1
      omega
    rw [if_pos (show 6 ≤ t.c.base.b by omega)]
    have := of_decide_eq_true ok
    omega
  exact of_decide_eq_true ok

private def triangle : List Line → Bool
  | [] => true
  | s::ss => (s::ss).all (test s) && triangle ss

private theorem triangle_sound (ls : List Line) (ok : triangle ls = true)
    (a : ∀ s ∈ ls, thin s) :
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

def fast (n m : Nat) (P : Prices) (ls : List Line) (q z β : Nat) (g : Int) (e ehi lo w d lim target : Int) : Bool :=
  decide (0 < (n:Int)*P.a + (m:Int)*P.h + min (P.m*(8*(n:Int)+e)) (P.m*(8*(n:Int)+ehi)) +
    min (((P.w:Int)+g)*lo + (m:Int)*((β:Int)*(w-lo))) (((P.w:Int)+g)*w) + (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (entry n m P q z β g e w lim) &&
  ls.all (fun s => decide (thin s)) && triangle ls

theorem compact (n m : Nat) (P : Prices) (ls : List Line) (q z β : Nat) (g : Int) (e ehi lo w d lim target : Int)
    (ok : fast n m P ls q z β g e ehi lo w d lim target = true) :
    Accepts n m e ehi lo w d lim target := by
  simp only [fast,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨P,ls,q,z,β,g,?_⟩
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨ok.1.1,triangle_sound ls ok.2 ok.1.2⟩

end Erdos151.Order67.Master.Spend38.Sloped.Conflict
