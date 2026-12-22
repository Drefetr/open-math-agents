import Order67G11PoolData

/-! Minimum number of vertices with at least r neighbours of degree
eight in the current union of critical supports. The excess e is
measured inside that union. The initial dense count u is preserved as
an upper bound. -/
namespace Erdos151.Order67.G11Core

def dynamicCount (r t u e : Nat) : Nat :=
  let h := min u e
  if r = 0 then t
  else if r = 1 then max (t-(8*h+e)/8) ((8*t+12-8*h)/13)
  else max (t-(8*h+e)/7) ((7*t+11-8*h)/12)

end Erdos151.Order67.G11Core
