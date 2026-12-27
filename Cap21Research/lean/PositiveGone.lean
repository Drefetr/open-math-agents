import PositivePlan

/-! The deletion states depend on q,b,a. Maximise the part involving
    m once, and check all the admissible excess and bare labels. -/
namespace Erdos151.Cap21.Limit.PositiveScreen
open Erdos151.PriceCheck Erdos151.PriceCheck.Paired Erdos151.PriceCheck.Paired.Live
open Erdos151.Adaptive.Trial (initial)
open Erdos151.GeneralLower.PaidDeletion.DirectBand (CutRow)

namespace Plan

def fixed (p : Plan) (x : CutRow) :=
  P.host p.b 0 x - p.b.inactive*(2*(x.h:ℤ)+x.r) - p.seed.fee x

def bestBase (p : Plan) (x : CutRow) :=
  estimate ((interval x.q (21-x.b)).map fun m => p.fixed {x with m := m})

def variablePart (p : Plan) (x : CutRow) (pre : Bool) (e B : ℤ) :=
  -(p.b.paid:ℤ)*(16+2*e+4*B) - (if pre then (p.b.energy:ℤ)*(2*e) else 0) +
    (p.b.cuts.map fun j => P.cut j (-20) x pre e B).sum +
    (p.crossing:ℤ)*(2*B-x.b-x.h)

def delRow (p : Plan) (x : CutRow) : Bool :=
  (labels x).all fun ⟨e,B⟩ =>
    decide ((-20 ≤ P.height e B → p.bestBase x + p.variablePart x true e B +
       (p.rule 0 0).deletion true e + (if p.low ≤ P.height e B ∧ e = x.excess ∧ B = x.b then (p.credit:ℤ) else 0) ≤ p.l.pre) ∧
      (P.height e B ≤ -20 → p.bestBase x + p.variablePart x false e B +
        (p.rule 0 0).deletion false e ≤ p.l.last))

def delTest (p : Plan) (q : ℕ) :=
  (interval 0 (21-q)).all fun b => (interval 0 b).all fun a =>
    let x : CutRow := ⟨q,b,a,q,true⟩
    !p.active x || p.delRow x

theorem deletion {p : Plan} (ok : ∀ q ∈ interval 8 21, p.delTest q)
    {x : CutRow} (v : P.valid x) (on : x.live = true) (cap : p.active x) : p.gone x := by
  obtain ⟨m,b,a,q,l⟩ := x
  change l = true at on
  subst l
  change m ≠ 1 ∧ m+b ≤ 21 ∧ a ≤ b ∧ q ≤ m ∧ (true = true → 8 ≤ q) at v
  obtain ⟨_,mb,ab,qm,lo⟩ := v
  specialize lo rfl
  let y : CutRow := ⟨q,b,a,q,true⟩
  let x : CutRow := ⟨m,b,a,q,true⟩
  have c : p.active y = true := cap
  have test : (!p.active y || p.delRow y) = true :=
    List.all_eq_true.mp (List.all_eq_true.mp (ok q (in_interval lo (by omega)))
      b (in_interval (by omega) (by omega))) a (in_interval (by omega) ab)
  rw [c] at test
  have good : p.delRow y := test
  have le : p.fixed x ≤ p.bestBase y :=
    estimate_upper (List.mem_map.mpr ⟨m,in_interval qm (by dsimp [y]; omega),rfl⟩)
  refine List.all_eq_true.mpr ?_
  rintro ⟨e,B⟩ mem
  have bound (pre : Bool) :
      pick P p.seed (-20) x pre e B ≤ p.bestBase y + p.variablePart y pre e B := by
    refine le_trans (le_of_eq ?_) (add_le_add_left le (p.variablePart y pre e B))
    unfold fixed variablePart pick Model.pick
    change _ = P.host p.seed.b 0 x - p.seed.b.inactive*(2*(x.h:ℤ)+x.r) - p.seed.fee x +
      (-(p.seed.b.paid:ℤ)*(16+2*e+4*B) - (if pre then (p.seed.b.energy:ℤ)*(2*e) else 0) +
        (p.seed.b.cuts.map fun j => P.cut j (-20) x pre e B).sum +
        (p.seed.crossing:ℤ)*(2*B-x.b-x.h))
    ring
  obtain ⟨s,t⟩ := of_decide_eq_true (List.all_eq_true.mp good (e,B) mem)
  exact decide_eq_true ⟨fun h => le_trans (add_le_add_left (add_le_add_left (bound true) _) _) (s h),
    fun h => le_trans (add_le_add_left (bound false) _) (t h)⟩

#print axioms deletion
end Plan
end Erdos151.Cap21.Limit.PositiveScreen
