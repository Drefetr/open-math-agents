import Order67G11EnergyDrop
import Order67G11DynamicData
import Order67G11PoolScan

/-! At each step let the graph choose how many vertices disappear after
the rule is selected. The number of remaining live vertices lies in [t,T].
The upper bound on their internal excess is e. The initial excess is
at least l, the initial dense count at most u, and the initial bare
shortfall at most d. The step number i counts earlier deletions. -/
namespace Erdos151.Order67.G11Core.Dynamic

def suffix (z : Nat) (next : Nat → Nat) : Nat → Nat
  | 0 => z
  | n+1 => min (suffix z next n) (next (n+3))

def quoteAt (r t e u l d i later : Nat) : Nat :=
  let k := dynamicCount r t u e
  if k = 0 then 0 else poolPrice k d l i + later

def best (t T e u l d i z : Nat) (next : Nat → Nat) : Nat :=
  let many := suffix z next (T-23)
  let pair := min many (next 2)
  let any := min pair (next 1)
  max (quoteAt 2 t e u l d i many)
    (max (quoteAt 1 t e u l d i pair) (quoteAt 0 t e u l d i any))

def solve (u l d : Nat) : Nat → Nat → Nat → Nat → Nat → Nat
  | 0, _, _, _, _ => 0
  | fuel+1, i, t, T, e =>
    let z := 4 * PoolScan.triangle (i+1)
    best t T e u l d i z fun c =>
      if 21+c ≤ T ∧ 2+energyDrop c ≤ e then
        solve u l d fuel (i+1) (max 21 (t-c)) (T-c) (e-energyDrop c)
      else z

end Erdos151.Order67.G11Core.Dynamic
