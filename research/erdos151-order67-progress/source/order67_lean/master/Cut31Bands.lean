import order67_lean.master.Cut31Bill

/-! A linear adjustment to the price of a pure high covers the entire
width interval using the same edge prices. -/
namespace Erdos151.Order67.Master.Cut31.Sloped

def tilt (P : Prices) (k w : Int) : Prices := {P with h := P.h + k*w}

def pos (M : Int) (P : Prices) (k w : Int) : Int :=
  31*P.a + 35*(P.h+k*w) + P.mx + P.m * M + (P.w:Int)*w

def cellsOk (M : Int) (P : Prices) (k l u : Int) (cells : List Cell) : Bool :=
  decide (0 < pos M P k l ∧ 0 < pos M P k u) &&
  (cells.map (fun s => s.base.tag) == tags) &&
  cells.all (checkOne M (tilt P k l) l) &&
  cells.all (checkOne M (tilt P k u) u)

def pairOk (a b : List Cell) : Bool :=
  a.all (fun s => b.all (fun t => decide (cost s t + cost t s ≤ 0)))

theorem pair_append {a b : List Cell} (aa : pairOk a a = true)
    (ab : pairOk a b = true) (bb : pairOk b b = true) :
    pairOk (a ++ b) (a ++ b) = true := by
  simp only [pairOk,List.all_eq_true,decide_eq_true_eq,List.mem_append] at *
  rintro i (ia|ib) j (ja|jb)
  · exact aa _ ia _ ja
  · exact ab _ ia _ jb
  · rw [Int.add_comm]
    exact ab _ ja _ ib
  exact bb _ ib _ jb

def Band (M : Int) (l u : Int) : Prop :=
  ∃ (P : Prices) (k : Int) (cells : List Cell),
    cellsOk M P k l u cells = true ∧ pairOk cells cells = true

end Erdos151.Order67.Master.Cut31.Sloped
