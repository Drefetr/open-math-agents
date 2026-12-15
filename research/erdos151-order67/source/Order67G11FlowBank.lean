import Order67G11FlowRefine

/-! Index already proved boxes by the successive low bits of a natural
number. A lookup certifies a new box only after checking containment. -/
namespace Erdos151.Order67.G11Core.Flow

inductive Bank where
  | leaf (c : Cell)
  | fork (a b : Bank)

namespace Bank

def get (b : Bank) (j : Nat) : Cell :=
  match b with
  | .leaf c => c
  | .fork l r => if j % 2 = 0 then l.get (j/2) else r.get (j/2)

def Sound (b : Bank) : Prop := ∀ j, Paid (b.get j)

theorem sound_leaf {c : Cell} (h : Paid c) : (leaf c).Sound := by
  intro j
  exact h

theorem sound_fork {a b : Bank} (ha : a.Sound) (hb : b.Sound) : (fork a b).Sound := by
  intro j
  rw [get]
  split
  · exact ha (j/2)
  · exact hb (j/2)

def nil : Bank := .leaf ⟨0,1,0,0,0,0,0,0⟩

theorem sound_nil : nil.Sound :=
  sound_leaf (Cell.paid_empty (by decide))

/-- Index zero certifies an empty box. Positive indices encode a path
through the bank, with index one corresponding to the all-left path. -/
def hit (b : Bank) (j : Nat) (p : Cell) : Bool :=
  let a := p.narrow
  if j = 0 then decide (a.T < a.t ∨ a.E < a.l)
  else
    let c := b.get (j-1)
    decide (c.i = a.i ∧ c.t ≤ a.t ∧ a.T ≤ c.T ∧ c.l ≤ a.l ∧
      a.E ≤ c.E ∧ a.U ≤ c.U ∧ a.D ≤ c.D ∧ a.v ≤ c.v)

theorem paid_of_hit {b : Bank} {j : Nat} {p : Cell}
    (sound : b.Sound) (hit : b.hit j p = true) : Paid p := by
  apply Cell.of_narrow
  unfold Bank.hit at hit
  dsimp only at hit
  split at hit
  · exact Cell.paid_empty (of_decide_eq_true hit)
  · obtain ⟨hi,ht,hT,hl,hE,hU,hD,hv⟩ := of_decide_eq_true hit
    exact Paid.weaken (sound (j-1)) hi ht hT hl hE hU hD hv

#print axioms sound_leaf
#print axioms sound_fork
#print axioms sound_nil
#print axioms paid_of_hit
end Bank
end Erdos151.Order67.G11Core.Flow
