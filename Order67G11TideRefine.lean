import Order67G11TideWin

/-! Tightening bounds by the numerical constraints on a live state
preserves every legal instance, including both endpoints of each split. -/
namespace Erdos151.Order67.G11Core.Tide

def Cell.narrow (p : Cell) : Cell :=
  let e0 := (max (max (if p.U ≤ 4 then 10 else 8) p.l) (max ((14*p.t+47)/48) (2*p.t-10*p.U)) + 1)/2*2
  let e1 := min (min p.E (5*p.U)) (min p.D (min (5*p.T) (99-p.t-9*p.i)))/2*2
  let t1 := min (min p.T ((e1+10*p.U)/2)) (min (48*e1/14) (min 43 (99-9*p.i-e0)))
  ⟨p.i,p.t,t1,e0,e1,p.U,min p.D (5*t1),p.v⟩

theorem Cell.of_narrow {p : Cell} (h : Paid p.narrow) : Paid p := by
  intro u t e d v hu ht hT hl hE hD hv ok
  obtain ⟨first,top,energy,even,low,debt,cap,dense,contacts,density,five⟩ := ok
  have lower : p.narrow.l ≤ e := by
    unfold Cell.narrow
    dsimp only
    split <;> omega
  have upper : e ≤ p.narrow.E := by
    unfold Cell.narrow
    dsimp only
    omega
  have bound : t ≤ p.narrow.T := by
    change t ≤ min (min p.T ((p.narrow.E+10*p.U)/2))
      (min (48*p.narrow.E/14) (min 43 (99-9*p.i-p.narrow.l)))
    omega
  have bill : d ≤ p.narrow.D := by
    change d ≤ min p.D (5*p.narrow.T)
    omega
  exact h hu ht bound lower upper bill hv ⟨first,top,energy,even,low,debt,cap,dense,contacts,density,five⟩

theorem Cell.paid_empty {p : Cell} (h : p.T < p.t ∨ p.E < p.l) : Paid p := by
  intro u t e d v hu ht hT hl hE
  omega

theorem Cell.cut_t {p : Cell} (k : Nat) (h : Paid {p with T := k})
    (j : Paid {p with t := k+1}) : Paid p := by
  intro u t e d v hu ht hT hl hE hD hv ok
  by_cases small : t ≤ k
  · exact h hu ht small hl hE hD hv ok
  exact j hu (show k+1 ≤ t by omega) hT hl hE hD hv ok

theorem Cell.cut_e {p : Cell} (k : Nat) (h : Paid {p with E := k})
    (j : Paid {p with l := k+1}) : Paid p := by
  intro u t e d v hu ht hT hl hE hD hv ok
  by_cases small : e ≤ k
  · exact h hu ht hT hl small hD hv ok
  exact j hu ht hT (show k+1 ≤ e by omega) hE hD hv ok

#print axioms Cell.of_narrow
#print axioms Cell.paid_empty
#print axioms Cell.cut_t
#print axioms Cell.cut_e
end Erdos151.Order67.G11Core.Tide
