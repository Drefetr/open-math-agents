/-! Arithmetic common to live-vertex selection and the finite check.
Here t counts possible vertices, u counts those of marked degree at least
nine, and E is the initial sum of excess marked degrees over eight. -/
namespace Erdos151.Order67.G11Core

def poolCount (r t u E : Nat) : Nat :=
  if r = 0 then t else max (t-(8*u+E)/7) ((7*t+11-8*u)/12)

def poolPrice (k δ E i : Nat) : Nat :=
  36 - min 20 (min (4*((δ+5*i)/k)) ((4*δ-E+28*i)/k))

def starBonus (d b k : Nat) := if k+1 = d-b then d-b-3 else 0

def currentSize (r t m j i : Nat) : Nat :=
  if i = 0 then t else m + (j-1-i)*(r+1)

def currentRule (r T m j i : Nat) : Nat :=
  if i+1 = j ∧ T < m+11+19*(j-1) then 0 else r

def stepPrice (r m t u E δ j i : Nat) : Nat :=
  poolPrice (poolCount (currentRule r (t+E) m j i) (currentSize r t m j i) u E) δ E i

end Erdos151.Order67.G11Core
