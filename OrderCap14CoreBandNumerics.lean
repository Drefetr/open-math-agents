import OrderCap14BandNumerics

/-! The shared band scan using the comparison floors from the core tables. -/
namespace Order85Numerics.Cap14CoreBand

open Cap14Band (Prices cost upper rootBase rootDepth excessCount gapCount debtMax Potential excess_mem)

def priced (m : Nat) : Bool := decide (54 ≤ m ∧ m ≤ 71)

def marginAt (n m : Nat) (r : Prices) (g z : Nat) (v : Nat) : Bool :=
  let d : Int := (rootBase n m+g : Nat)+(z : Int)
  let u := upper n d
  decide (cost n m r g-2*(z : Int) ≤ u →
    if priced m then
      (r.weight m : Int)*u <
        4*(m : Int)*r.intercept+(r.loss : Int)*Cap14Band.pure n d+((min 60000 v : Nat) : Int)-
          (2*(r.weight m : Int)-r.loss+r.rho)*(z : Int)
    else False) || !Order85Feasibility.feasible 27 18 (rootDepth n m) g z n

def marginEntry (n m : Nat) (r : Prices) (rows : Nat → Prod Nat Nat) (g : Nat) : Bool :=
  (List.range (excessCount n m r g)).all fun z =>
    marginAt n m r g z (Cap14Band.value rows (rootDepth n m) g)

def marginSlice (n m : Nat) (r : Prices) (rows : Nat → Prod Nat Nat)
    (start width : Nat) : Bool :=
  (List.range' start width).all (marginEntry n m r rows)

structure Certificate (m : Nat) (r : Prices) where
  potential : Potential m (r.weight m) r.loss r.rho
  margins : ∀ n, 85 ≤ n → n ≤ 97 → m < n →
    (List.range (gapCount n m)).all (marginEntry n m r potential.rows) = true

structure OrdinaryCertificate (m : Nat) (r : Prices) where
  unpriced : priced m = false
  margins : ∀ n, 85 ≤ n → n ≤ 97 → m < n →
    (List.range (gapCount n m)).all (marginEntry n m r (fun _ => (0,0))) = true

theorem margins_of_slices {n m r rows b} (cover : gapCount n m ≤ b*8)
    (checked : ∀ i, i < b → marginSlice n m r rows (i*8) 8 = true) :
    (List.range (gapCount n m)).all (marginEntry n m r rows) = true :=
  coverSlices (by decide : 0 < 8) cover checked

theorem margin_of_scan {n m g z : Nat} {r : Prices} {rows : Nat → Prod Nat Nat}
    (scan : (List.range (gapCount n m)).all (marginEntry n m r rows) = true)
    (domain : rootBase n m+g+z ≤ debtMax n)
    (eligible : cost n m r g-2*(z : Int) ≤ upper n ((rootBase n m+g : Nat)+(z : Int)))
    (possible : Order85Feasibility.feasible 27 18 (rootDepth n m) g z n = true) :
    if priced m then
      (r.weight m : Int)*upper n ((rootBase n m+g : Nat)+(z : Int)) <
        4*(m : Int)*r.intercept+(r.loss : Int)*Cap14Band.pure n ((rootBase n m+g : Nat)+(z : Int))+
          ((min 60000 (Cap14Band.value rows (rootDepth n m) g) : Nat) : Int)-
          (2*(r.weight m : Int)-r.loss+r.rho)*(z : Int)
    else False := by
  have row := List.all_eq_true.mp scan g (List.mem_range.mpr (by unfold gapCount; omega))
  have check := List.all_eq_true.mp row z (List.mem_range.mpr (excess_mem domain eligible))
  unfold marginAt at check
  simp only [possible, Bool.not_true, Bool.or_false] at check
  exact of_decide_eq_true check eligible

end Order85Numerics.Cap14CoreBand
