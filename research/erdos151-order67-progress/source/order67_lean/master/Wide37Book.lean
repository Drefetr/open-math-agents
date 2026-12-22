import order67_lean.master.Wide37Linear

/-! Priced rows for the ordinary roots, and a second row at roots
meeting both inactive lows where no direct deletion is available. -/
namespace Erdos151.Order67.Master.Wide37
open Five36 (Prices Row)
open Five36.Sloped (Cell Rate shift)
open Wide36 (tags tilt)
open Reduction Exterior41 LowerPrices Lower33

def secondary : List (Nat × Nat × Nat) :=
  tags.filter fun v => decide (6 ≤ v.1 ∧ v.1 = v.2.2 ∧ v.1 = v.2.1 + 2)

def quota (ia : Nat) : Int := if ia = 2 then 5 else 0

def rowsOk (ia m : Nat) (z : Int) (cap : Nat) (b : Nat → Int → Nat)
    (P : Prices) (k l u : Int) (fee : Nat) (reg ext : List Cell) : Bool :=
  decide (quota ia * fee < pos m z P k l ∧ quota ia * fee < pos m z P k u) &&
  (reg.map (fun s => s.base.tag) == tags) &&
  (ext.map (fun s => s.base.tag) == secondary) &&
  reg.all (checkOne 1 m z cap b (tilt P k l) l) &&
  reg.all (checkOne 1 m z cap b (tilt P k u) u) &&
  ext.all (checkOne 2 m z cap b (tilt (shift P (-(fee:Int))) k l) l) &&
  ext.all (checkOne 2 m z cap b (tilt (shift P (-(fee:Int))) k u) u)

def Book (ia m : Nat) (z : Int) (cap : Nat) (l u : Int) : Prop :=
  ∃ (P : Prices) (b : Nat → Int → Nat) (k : Int) (fee : Nat) (reg ext : List Cell),
    rowsOk ia m z cap b P k l u fee reg ext = true ∧ pairOk b (reg ++ ext) (reg ++ ext) = true

def easy (b : Nat → Int → Nat) (n : Int) (s : Cell) : Bool :=
  decide (s.base.root = 0 ∧ s.base.clip = 0 ∧ busy b s.base = 0 ∧
    (if 6 ≤ s.base.b then 0 ≤ s.base.highRate ∧ -n ≤ s.base.lowRate
     else n ≤ s.base.highRate ∧ 0 ≤ s.base.lowRate)) &&
    s.base.priv.isEmpty && s.rates.isEmpty

private theorem quick {b : Nat → Int → Nat} {n : Int} {s t : Cell}
    (a : easy b n s = true) (c : easy b n t = true) :
    cost b s t + cost b t s ≤ 0 := by
  simp only [easy, Bool.and_eq_true, decide_eq_true_eq, List.isEmpty_iff] at a c
  obtain ⟨⟨⟨r,s₀,v,h⟩,p⟩,l⟩ := a
  obtain ⟨⟨⟨r',s₀',v',h'⟩,p'⟩,l'⟩ := c
  simp only [cost,Wide36.cost,Wide36.charge,r,s₀,v,p,l,r',s₀',v',p',l',
    List.map_nil,List.sum_nil,Int.natCast_zero,Int.zero_mul]
  split at h <;> split at h' <;> (repeat' split) <;> omega

def hard (b : Nat → Int → Nat) (n : Int) (a : List Cell) : List Cell :=
  a.filter (fun s => !easy b n s)

theorem cover {b : Nat → Int → Nat} {n : Int} {a : List Cell}
    (price : pairOk b (hard b n a) a = true) : pairOk b a a = true := by
  simp only [List.all_eq_true, decide_eq_true_eq, pairOk, hard, List.mem_filter] at *
  intro s hs t ht
  by_cases x : easy b n s = true
  · by_cases y : easy b n t = true
    · exact quick x y
    rw [Int.add_comm]
    exact price _ ⟨ht,by simp [y]⟩ _ hs
  exact price _ ⟨hs,by simp [x]⟩ _ ht

theorem splitCover {b : Nat → Int → Nat} {s t c : List Cell}
    (x : pairOk b s t = true) (y : pairOk b s c = true) :
    pairOk b s (t ++ c) = true := by
  simp only [List.all_eq_true, decide_eq_true_eq,pairOk,List.mem_append] at *
  rintro i u j (v|v)
  · exact x _ u _ v
  exact y _ u _ v

end Erdos151.Order67.Master.Wide37
