import Init

namespace Erdos151.Order67.Master.Joint

inductive CapsTree where
  | empty
  | node (key value : Nat) (left right : CapsTree)

def CapsTree.get (k : Nat) : CapsTree → Nat
  | .empty => 0
  | .node n v l r => if k = n then v else if k < n then l.get k else r.get k

def atSlot (v pass w : Nat) := (v >>> (40*pass + 4*w)) &&& 15

def monotoneWord (v : Nat) : Bool :=
  (List.range 3).all fun p => (List.range 9).all fun w =>
    decide (atSlot v p w ≤ atSlot v p (w+1))

def CapsTree.valid : CapsTree → Bool
  | .empty => true
  | .node _ v l r => monotoneWord v && l.valid && r.valid

theorem CapsTree.ok (t : CapsTree) (a : t.valid = true) (k : Nat) :
    monotoneWord (t.get k) = true := by
  induction t with
  | empty => rw [get];decide +kernel
  | node n v l r ih jh =>
    simp only [valid,Bool.and_eq_true] at a
    rw [get]
    split
    · exact a.1.1
    split
    · exact ih a.1.2
    exact jh a.2

end Erdos151.Order67.Master.Joint
