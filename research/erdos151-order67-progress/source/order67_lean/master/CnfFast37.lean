import order67_lean.master.CnfPrice37

/-! Check one triangle of the symmetric price matrix. On a low
row the only possible cost is the price of a high neighbour. -/
namespace Erdos151.Order67.Master.Spend37.Sloped.Conflict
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

private def quick (r : Rate) (b t : Nat) (lim : Int) : Bool :=
  if r.pin = 0 ∧ (r.conflict:Int)*lim ≤ r.fill then true else options r b t lim

private theorem quick_eq (r : Rate) (b t : Nat) (lim : Int) :
    quick r b t lim = options r b t lim := by
  unfold quick
  split
  · next low =>
    symm
    unfold options
    simp only [List.all_eq_true,decide_eq_true_eq]
    intro z _ i _ j _ _
    have pay := Int.mul_le_mul_of_nonneg_left
      (show lim - (Conflict37.demand b t z i j:Int) ≤ lim by omega) (Int.natCast_nonneg r.conflict)
    have neg := Int.mul_nonneg (Int.natCast_nonneg r.port) (Int.natCast_nonneg j)
    simp only [localPrice,low.1,Int.natCast_zero,Int.zero_mul]
    omega
  rfl

private def quickRate (r : Rate) (b t : Nat) (lim : Int) : Bool :=
  (if b = 11 ∨ b = 12 then quick r b t lim
    else decide (r.pin = 0 ∧ r.port = 0 ∧ r.conflict = 0 ∧ r.fill = 0)) &&
  decide (r.dom = 0 ∨ 6 ≤ b) && decide (r.busy = 0 ∨ b = 12)

private def quickEntry (P : Prices) (q z : Nat) (g e w lim : Int) (s : Line) : Bool :=
  let r := s.c.base
  decide (r.root = 0 ∨ 6 ≤ r.b) &&
  decide (r.clip = 0 ∨ 10 ≤ r.b ∧ r.b ≤ 13) &&
  r.priv.all (LowerPrices.allowed r.index) &&
  (s.c.rates.all fun i => decide (allowed 1 r i)) &&
  quickRate s.r r.b r.t lim &&
  decide (term P r + (if 6 ≤ r.b then 0 else (q:Int)*(5-(r.b:Int)) + (z:Int)*((r.b:Int)-r.t)) +
    g*((r.d:Int)+r.b) + value 1 1 w r + (s.c.rates.map (vertex e w r)).sum + bonus s.r r.b r.t ≤ 0)

private theorem quick_entry (P : Prices) (q z : Nat) (g e w lim : Int) :
    quickEntry P q z g e w lim = entry P q z g e w lim := by
  funext s
  simp only [quickEntry,quickRate,quick_eq,entry,allowedRate]

def fast (P : Prices) (ls : List Line) (q z : Nat) (g : Int) (e w d lim target : Int) : Bool :=
  decide (0 < 30*P.a + 37*P.h + P.m*(240+e) + ((P.w:Int)+g)*w + (q:Int)*d + (z:Int)*(2*target)) &&
  (ls.map (fun s => s.c.base.tag) == tags) &&
  ls.all (quickEntry P q z g e w lim) &&
  ls.all (fun s => decide (thin s)) && triangle ls

theorem compact (P : Prices) (ls : List Line) (q z : Nat) (g : Int) (e w d lim target : Int)
    (ok : fast P ls q z g e w d lim target = true) :
    Accepts e w d lim target := by
  simp only [fast,quick_entry,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ok
  refine ⟨P,ls,q,z,g,?_⟩
  simp only [valid,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨ok.1.1,triangle_sound ls ok.2 ok.1.2⟩

end Erdos151.Order67.Master.Spend37.Sloped.Conflict
