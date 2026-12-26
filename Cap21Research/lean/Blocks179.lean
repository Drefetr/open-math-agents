import Rows179

/-! Certify each part of a long input column separately. The same
    length proofs control the radix shifts in every live column. -/
namespace Erdos151.Cap21.Replay
open Erdos151.PriceCheck Word

set_option maxRecDepth 65536
set_option maxHeartbeats 0

structure Part (f : Row → ℤ) (r : ℤ) (zs : List ℕ) where
  raw : ℤ
  ok : encode f r (zs.flatMap (chunk true)) = some raw

def part (f : Row → ℤ) (r : ℤ) (zs : List ℕ) (x : ℤ)
    (ok : pack true f r zs = some x) : Part f r zs := ⟨x,pack_ok ok⟩

private def link {f : Row → ℤ} {r : ℤ} {xs ys : List ℕ} {n : ℕ}
    (p : Part f r xs) (q : Part f r ys) (size : (xs.flatMap (chunk true)).length = n) :
    Part f r (xs ++ ys) where
  raw := p.raw + radix n * q.raw
  ok := by
    rw [List.flatMap_append,← size]
    exact join p.ok q.ok

def z0 := interval 0 11
def z1 := interval 12 13
def z2 := interval 14 15
def z3 := interval 16 21

private theorem size0 : (z0.flatMap (chunk true)).length = 6969 := by decide +kernel
private theorem size1 : (z1.flatMap (chunk true)).length = 6765 := by decide +kernel
private theorem size2 : (z2.flatMap (chunk true)).length = 6384 := by decide +kernel

def liveColumn {f : Row → ℤ} {r : ℤ} (a : Part f r z0) (b : Part f r z1)
    (c : Part f r z2) (d : Part f r z3) (hr : 2*r < B) : Column true f :=
  let col := link a (link b (link c d size2) size1) size0
  load (size_eq true) f r col.raw hr col.ok

#print axioms liveColumn
end Erdos151.Cap21.Replay
