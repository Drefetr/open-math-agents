import Order67G11FlowMove
import Order67G11FlowStart

/-! A finite proof tree can split the current box or pay for it by a
single choice of rule. At the next deletion step it may use any previously
proved cell containing the required inputs. Each reference is checked. -/
namespace Erdos151.Order67.G11Core.Flow

inductive Plan where
  | empty
  | choose (w : Choice) (moves : List Move)
  | pop (k : Nat) (lo hi : Plan)
  | excess (k : Nat) (lo hi : Plan)

def Plan.run (B : Bank) (p : Cell) : Plan → Bool
  | .empty => decide (p.narrow.T < p.narrow.t ∨ p.narrow.E < p.narrow.l)
  | .choose w moves => sweep B p.narrow w moves
  | .pop k lo hi =>
    lo.run B {p.narrow with T := k} && hi.run B {p.narrow with t := k+1}
  | .excess k lo hi =>
    lo.run B {p.narrow with E := k} && hi.run B {p.narrow with l := k+1}

theorem Plan.paid {B : Bank} {p : Cell} {g : Plan} (sound : B.Sound)
    (ok : g.run B p = true) : Paid p := by
  induction g generalizing p with
  | empty =>
    apply Cell.of_narrow
    rw [run] at ok
    exact Cell.paid_empty (of_decide_eq_true ok)
  | choose w moves =>
    apply Cell.of_narrow
    rw [run] at ok
    exact paid_of_sweep sound ok
  | pop k lo hi ih jh =>
    apply Cell.of_narrow
    rw [run,Bool.and_eq_true] at ok
    exact Cell.cut_t k (ih ok.1) (jh ok.2)
  | excess k lo hi ih jh =>
    apply Cell.of_narrow
    rw [run,Bool.and_eq_true] at ok
    exact Cell.cut_e k (ih ok.1) (jh ok.2)

/-- Match the shape of the bank and prove each of its entries. -/
inductive Batch where
  | leaf (g : Plan)
  | fork (l r : Batch)

def Batch.run (B : Bank) : Bank → Batch → Bool
  | .leaf p, .leaf g => g.run B p
  | .fork a b, .fork l r => l.run B a && r.run B b
  | _, _ => false

theorem Batch.sound {B A : Bank} {d : Batch} (given : B.Sound)
    (ok : d.run B A = true) : A.Sound := by
  induction d generalizing A with
  | leaf g =>
    cases A with
    | leaf p =>
      rw [run] at ok
      exact Bank.sound_leaf (Plan.paid given ok)
    | fork a b => simp [run] at ok
  | fork l r ih jh =>
    cases A with
    | leaf p => simp [run] at ok
    | fork a b =>
      rw [run,Bool.and_eq_true] at ok
      exact Bank.sound_fork (ih ok.1) (jh ok.2)

/-- Initial boxes use all four parameters of the original graph.
The internal excess in the first payment can be smaller. -/
inductive Guide where
  | empty
  | pay (g : Plan)
  | cut (j k : Nat) (l r : Guide)

def Guide.run (B : Bank) (s : Start) : Guide → Bool
  | .empty => s.narrow.empty
  | .pay g => g.run B s.narrow.quote
  | .cut j k l r =>
    l.run B (s.narrow.left j k) && r.run B (s.narrow.right j k)

theorem Guide.covers {B : Bank} {s : Start} {g : Guide} (sound : B.Sound)
    (ok : g.run B s = true) : s.Covers := by
  induction g generalizing s with
  | empty =>
    rw [run] at ok
    exact Start.of_narrow (Start.of_empty ok)
  | pay g =>
    rw [run] at ok
    exact Start.of_narrow (Start.of_paid (Plan.paid sound ok))
  | cut j k l r ih jh =>
    rw [run,Bool.and_eq_true] at ok
    exact Start.of_narrow (Start.cut j k (ih ok.1) (jh ok.2))

deriving instance DecidableEq for Start

theorem Guide.join {s left right : Start} (j k : Nat)
    (l : left.Covers) (r : right.Covers)
    (split : s.narrow.left j k = left ∧ s.narrow.right j k = right) :
    s.Covers := by
  rw [← split.1] at l
  rw [← split.2] at r
  exact Start.of_narrow (Start.cut j k l r)

#print axioms Plan.paid
#print axioms Batch.sound
#print axioms Guide.covers
#print axioms Guide.join
end Erdos151.Order67.G11Core.Flow
