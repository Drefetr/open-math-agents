import order67_lean.master.MiddleRows

/-! A price on every degree, bare degree and count of bare
neighbours below the high threshold. The two slot prices charge
the two ends of the same physical edge separately. -/
namespace Erdos151.Order67.Master.LowPrice
noncomputable section

structure Row where
  d : Nat
  b : Nat
  p : Nat
  sh : Int
  clip : Int
  toY : Int
  toL : Int

structure Price where
  top : Int
  goal : Int
  scale : Int
  high : Int
  live : Int
  lone : Int
  debt : Int
  rows : List Row

def floor (d p : Nat) : Int :=
  if p ≤ 1 then min (minimum12 d 0) (minimum12 d 1) else minimum12 d 0

def demand (b p : Nat) : Int :=
  2 * (33 - (p : Int) - (if b = 11 then 8 else if b = 12 then 3 else 0))

def charge (b p : Nat) : Int := (p : Int) + min (14 - (b : Int)) (p : Int)

def rhs (q : Price) (v : Row) : Int :=
  if 6 ≤ v.b then q.high else
  q.live + q.debt * (5 - (v.b : Int)) + q.lone * (13 - (v.d : Int))

def cost (q : Price) (v : Row) : Int :=
  q.scale * ((v.d : Int) + v.b) +
  v.sh * (q.top - floor v.d v.p) - v.clip * demand v.b v.p +
  ((v.b : Int) - v.p) * v.toY + (v.p : Int) * v.toL

def arc (v u : Row) : Int :=
  v.clip * charge v.b u.p - v.sh * (2 * ((u.d : Int) + u.b)) -
  (if 6 ≤ u.b then v.toY else v.toL)

def valid (q : Price) (v : Row) : Prop :=
  0 ≤ v.sh ∧ 0 ≤ v.clip ∧ (v.b < 6 → v.sh = 0 ∧ v.toL = 0) ∧
  (v.b < 11 → v.clip = 0) ∧ cost q v ≤ rhs q v

instance (q : Price) (v : Row) : Decidable (valid q v) := by
  unfold valid; infer_instance

def hasRow (q : Price) (d b p : Nat) : Bool :=
  q.rows.any fun v => v.d == d && v.b == b && v.p == p

def covers (q : Price) : Bool :=
  (List.range 14).all fun b => (List.range (b+1)).all fun p =>
    if b ≤ 5 then (List.range 8).all fun j => hasRow q (6+j) b p
    else (decide (11 ≤ b ∧ 17 < p+b) || hasRow q b b p)

def check (q : Price) : Bool :=
  covers q && q.rows.all (fun v => decide (valid q v)) &&
  (q.rows.all fun v => decide (v.b < 6) || q.rows.all fun u => decide (arc v u + arc u v ≤ 0)) &&
  decide (0 < q.scale ∧ q.debt ≤ 0 ∧ q.lone ≤ 0 ∧
    q.high*34 + q.live*33 + q.lone + q.debt*24 < q.scale*(q.goal+2))

end
end Erdos151.Order67.Master.LowPrice
