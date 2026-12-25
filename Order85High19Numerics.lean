import Order85High24Numerics
import Order85Feasibility

/-! Endpoint margin checks with the recursive tie-break filter. -/
namespace Order85Numerics.High19

open High26 (Prices)
open High24 (Potential)

def marginAt (k : Nat) (r : Prices) (g z : Nat) (value : Int) : Bool :=
  let d := 18+8*(k : Int)+(g : Int)+(z : Int)
  let y := (4988-18*d)/28
  let upper := 1700+2*y-d
  decide (0 ≤ y →
    4*(r.floor : Int)+40*((k : Int)+1)-2*(z : Int)-2*Order85Numerics.allowance k g ≤ upper →
    ((r.weight k : Int)*upper <
        4*(((84-k : Nat) : Int)*r.intercept+(r.inactiveIntercept-r.intercept)*19)+
          (r.loss : Int)*(190+y)+value-(2*(r.weight k : Int)-r.loss)*(z : Int))) ||
    !Order85Feasibility.feasible 27 18 k g z 66

def marginSlice (k : Nat) (r : Prices) (rows : Nat → Prod Nat Nat)
    (start len : Nat) : Bool :=
  (List.range' start len).all fun g =>
    (List.range (bound k k + 1 - g)).all fun z =>
      marginAt k r g z (value rows k g)

structure Certificate (k : Nat) (r : Prices) where
  potential : Potential k (r.weight k) r.loss
  margins : (List.range (bound k k+1)).all (fun g =>
    (List.range (bound k k+1-g)).all fun z =>
      marginAt k r g z (value potential.rows k g)) = true

theorem margins_of_slices {k r rows b} (cover : bound k k+1 ≤ b*4)
    (checked : ∀ i, i < b → marginSlice k r rows (i*4) 4 = true) :
    (List.range (bound k k+1)).all (fun g =>
      (List.range (bound k k+1-g)).all fun z =>
        marginAt k r g z (value rows k g)) = true :=
  coverSlices (by decide : 0 < 4) cover checked

theorem Certificate.margin {k r} (C : Certificate k r) {g z : Nat}
    (hg : g+z ≤ bound k k) :
    marginAt k r g z (value C.potential.rows k g) = true :=
  List.all_eq_true.mp (List.all_eq_true.mp C.margins g (List.mem_range.mpr (by omega)))
    z (List.mem_range.mpr (by omega))

end Order85Numerics.High19
