import order67_lean.selection32.Paths

/-! Six actual comparisons from one exterior triple. A crossing witness
fills the two copies without changing the prescribed interior and exterior
bits. Its budget is imposed once on the sum across all three pairs. -/
namespace Erdos151.Order67.Selection32
open Reduction Exterior41 Lower33
open scoped Classical

noncomputable section
variable {G : Host} {x : V} {a b : Paint} {mode : Mode} {row : PriceCase}
  {c : Triple} {z : V → Fin 3 → Nat}

structure Joined (G : Host) (x : V) (a b : Paint) where
  bits : Paint
  good : Good (inherited G (remaining x)) bits
  sameA : agrees G (inner G x) bits a
  sameO : agrees G (outside G) bits b

namespace Joined
def graph (d : Joined G x a b) := comparison G (remaining x) d.bits d.good
def cost (d : Joined G x a b) := edges (cut d.graph (remaining x))
def spent (d : Joined G x a b) := crossed G x d.bits d.good
def extra (d : Joined G x a b) := extra66 d.graph (remaining x)

theorem records (d : Joined G x a b) (hx : fives G x) :
    Records G x d.graph b := by
  refine ⟨fun _ _ n m t => ⟨n,m,.inl t⟩,?_⟩
  intro u v e t
  exact ⟨fun p => e.2.1 (p.symm ▸ hx.1),fun p => e.2.2 (p.symm ▸ hx.1),
    .inr ⟨e.1,(d.sameO u v e).trans t⟩⟩

theorem estimate (fees : Charges12) (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (pay : Paid G c z) {i : Fin 3} (d : Joined G x a (c i)) :
    0 ≤ d.extra ∧
    66*564 + penaltyAt G z i - 14 * (highBare G x : Int) + d.extra ≤ 116*d.cost :=
  comparison66 fees k cap hx.1 pay (d.records hx) (comparison_ok d.good)

theorem exact_cost (d : Joined G x a b) (hx : fives G x) :
    d.cost = edges (bareGraph G) - 5 + picked G (inner G x) a +
      picked G (outside G) b + d.spent :=
  comparison_mass hx d.good d.sameA d.sameO
end Joined

def secondColour (mode : Mode) (a : Paint) : Paint :=
  if mode = .parity then a else fun i j => !a i j

theorem second_good {F : Host} (h : Good F a) (mode : Mode) : Good F (secondColour mode a) := by
  unfold secondColour
  split
  · exact h
  · exact flip_good h

def crossingLimit (G : Host) (mode : Mode) : Int :=
  3 * crossings G + if mode = .parity ∧ 4 < crossings G then 3 else 0

theorem active_budget (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (bound : crossings G ≤ deficit G - exc (J G))
    (small : mode = .parity → 2 * picked G (inner G x) a ≤ edges (J G) - 9) :
    3 * (picked G (inner G x) a + picked G (inner G x) (secondColour mode a)) +
      crossingLimit G mode ≤ 3 * (edges (J G) - 8 + crossings G - parityUnit G mode) := by
  by_cases p : mode = .parity
  · have := small p
    simp only [secondColour,p,if_true,crossingLimit,true_and,parityUnit]
    split <;> split <;> omega
  · have := picked_complement G (inner G x) a
    rw [five_inner k cap hx] at this
    simp only [secondColour,crossingLimit,parityUnit,p,false_and,if_false]
    omega

structure Six (G : Host) (x : V) (mode : Mode) (c : Triple) (a : Paint) where
  first : ∀ i, Joined G x a (c i)
  second : ∀ i, Joined G x (secondColour mode a) (c i)

namespace Six
def cost (s : Six G x mode c a) :=
  (s.first 0).cost + (s.second 0).cost + (s.first 1).cost + (s.second 1).cost +
  (s.first 2).cost + (s.second 2).cost

def spent (s : Six G x mode c a) :=
  (s.first 0).spent + (s.second 0).spent + (s.first 1).spent + (s.second 1).spent +
  (s.first 2).spent + (s.second 2).spent

def extra (s : Six G x mode c a) :=
  (s.first 0).extra + (s.second 0).extra + (s.first 1).extra + (s.second 1).extra +
  (s.first 2).extra + (s.second 2).extra

theorem upper (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (bound : crossings G ≤ deficit G - exc (J G))
    (small : mode = .parity → 2 * picked G (inner G x) a ≤ edges (J G) - 9)
    (s : Six G x mode c a) (budget : s.spent ≤ crossingLimit G mode) :
    2*s.cost ≤ 3*(W G-36-2*M G) + 4*size3 G (outside G) c - 6*parityUnit G mode := by
  have := active_budget k cap hx bound small
  unfold spent at budget
  unfold cost size3
  rw [width_split,Joined.exact_cost _ hx,Joined.exact_cost _ hx,Joined.exact_cost _ hx,
    Joined.exact_cost _ hx,Joined.exact_cost _ hx,Joined.exact_cost _ hx]
  omega

theorem lower (fees : Charges12) (k : K4Free G) (cap : Cap G) (hx : fives G x)
    (pay : Paid G c z) (s : Six G x mode c a) :
    0 ≤ s.extra ∧
    6*66*564 + 2*highPenalty G z - 84*(highBare G x : Int) + s.extra ≤ 116*s.cost := by
  have h1 := Joined.estimate fees k cap hx pay (s.first 0)
  have h2 := Joined.estimate fees k cap hx pay (s.second 0)
  have h3 := Joined.estimate fees k cap hx pay (s.first 1)
  have h4 := Joined.estimate fees k cap hx pay (s.second 1)
  have h5 := Joined.estimate fees k cap hx pay (s.first 2)
  have h6 := Joined.estimate fees k cap hx pay (s.second 2)
  unfold cost extra
  rw [high_penalties]
  omega
end Six

/-- Local obligations discharged in Modes.lean. In plain and parity modes only crossing
assignments are requested. In slack mode the *same* six graphs must
also meet the local active and exterior root estimates. -/
def CrossingExtension (G : Host) (row : PriceCase) (c : Triple) : Prop :=
  K4Free G → Cap G → Deletions G → Admissible G (outside G) c →
  Needed G (outside G) c → crossings G ≤ 7 →
  ∀ x, fives G x → ∀ a : Paint, Good (inherited G (inner G x)) a →
    ∃ s : Six G x row.mode c a, s.spent ≤ crossingLimit G row.mode ∧
      (row.mode = .slack → localSlack G x ≤ 7*s.extra)

theorem comparison_bound (fees : Charges12) (k : K4Free G) (cap : Cap G) (del : Deletions G)
    (pay : Paid G c z) (ad : Admissible G (outside G) c) (need : Needed G (outside G) c)
    (bound : crossings G ≤ deficit G - exc (J G)) (seven : deficit G - exc (J G) ≤ 7)
    (par : row.mode = .parity → exc (J G) = 18)
    (ext : CrossingExtension G row c) : ComparisonInputs G row c z := by
  have localStep (x : V) : ∃ e : Int, fives G x →
      (∃ C : Int, 2*C ≤ 3*(W G-36-2*M G) + 4*size3 G (outside G) c -
        6*parityUnit G row.mode ∧
       6*66*564 + 2*highPenalty G z - 84*(highBare G x : Int) + e ≤ 116*C) ∧
      (row.mode = .slack → localSlack G x ≤ 7*e) ∧ 0 ≤ e := by
    by_cases hx : fives G x
    · obtain ⟨a,h,small⟩ := choose_inner k cap hx del row.mode par
      obtain ⟨s,budget,sl⟩ := ext k cap del ad need (Int.le_trans bound seven) x hx a h
      obtain ⟨nonneg,lo⟩ := s.lower fees k cap hx pay
      exact ⟨s.extra,fun _ => ⟨⟨s.cost,s.upper k cap hx bound small budget,lo⟩,sl,nonneg⟩⟩
    · exact ⟨0,fun f => (hx f).elim⟩
  let e : V → Int := fun x => Classical.choose (localStep x)
  have t (x : V) (hx : fives G x) := Classical.choose_spec (localStep x) hx
  exact ⟨e,fun x hx => (t x hx).1,fun p =>
    slack_of_roots k cap (fun x hx => (t x hx).2.1 p),fun _ x hx => (t x hx).2.2⟩

end
end Erdos151.Order67.Selection32
