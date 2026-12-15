import Order67G11DynamicSolve

/-! Closed interval cover for the initial four parameters. All entries
in a box use the same lower bound, evaluated at the adverse endpoints. -/
namespace Erdos151.Order67.G11Core.Dynamic

def test (w T e u d : Nat) : Bool :=
  decide (18266 ≤ 14*w+12*T+7*d) ||
  decide (11803 ≤ 9*w+7*T+2*e+4*u+7*d) ||
  decide (15900 ≤ 12*w+9*T+8*e+11*u+9*d) ||
  decide (12458 ≤ 9*w+9*T+9*e+23*u+7*d)

structure Box where
  t : Nat
  T : Nat
  e : Nat
  E : Nat
  u : Nat
  U : Nat
  d : Nat
  D : Nat

def first (u U : Nat) : Box := ⟨21,45,2,53,u,U,2,225⟩

def splitBox (b : Box) : Box × Box :=
  let t := 2*(b.T-b.t)
  let e := 3*(b.E-b.e)
  let u := 3*(b.U-b.u)
  let d := b.D-b.d
  if max (max e u) d ≤ t then
    ({b with T := (b.t+b.T)/2}, {b with t := (b.t+b.T)/2+1})
  else if max u d ≤ e then
    ({b with E := (b.e+b.E)/2}, {b with e := (b.e+b.E)/2+1})
  else if d ≤ u then
    ({b with U := (b.u+b.U)/2}, {b with u := (b.u+b.U)/2+1})
  else
    ({b with D := (b.d+b.D)/2}, {b with d := (b.d+b.D)/2+1})

def narrow (b : Box) : Box :=
  let l := max b.e b.u
  let h := min (min b.E (5*b.U)) (min (74-b.t) b.D)
  let v := max b.u ((l+4)/5)
  let V := min b.U (min h b.T)
  let s := max (max v b.t) ((b.d+4)/5)
  let S := min b.T (74-l)
  ⟨s,S,l,h,v,V,max b.d l,min b.D (5*S)⟩

def passes (b : Box) : Bool :=
  let a := narrow b
  decide (a.T < a.t ∨ a.E < a.e ∨ a.U < a.u ∨ a.D < a.d) ||
    test (solve a.U a.e a.D 7 0 a.t a.T a.E) (a.t+a.e) a.e a.u a.d

def check : Nat → Box → Bool
  | 0, _ => false
  | fuel+1, b =>
    if passes b then true
    else check fuel (splitBox b).1 && check fuel (splitBox b).2

end Erdos151.Order67.G11Core.Dynamic
