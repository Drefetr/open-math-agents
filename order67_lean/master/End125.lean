import order67_lean.master.Proof125
import order67_lean.master.Rows125Part0
import order67_lean.master.Rows125Part1
import order67_lean.master.Rows125Part2
import order67_lean.master.Rows125Part3
import order67_lean.master.Rows125Part4
import order67_lean.master.Rows125Part5
import order67_lean.master.Rows125Part6
import order67_lean.master.Rows125Part7
import order67_lean.master.Rows125Part8
import order67_lean.master.Rows125Part9
import order67_lean.master.Rows125Part10
import order67_lean.master.Rows125Part11
import order67_lean.master.Rows125Part12

namespace Erdos151.Order67.Master.Price125
open Reduction Exterior41 Lower33 PathRank

private theorem append_valid {l r : List Group}
    (a : ∀ g ∈ l, Valid g) (b : ∀ g ∈ r, Valid g) : ∀ g ∈ l ++ r, Valid g := by
  intro g hg
  exact (List.mem_append.mp hg).elim (a g) (b g)

theorem all_valid : ∀ g ∈ book, Valid g :=
  (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid (append_valid cover0 cover1) cover2) cover3) cover4) cover5) cover6) cover7) cover8) cover9) cover10) cover11) cover12)

theorem small {G Q : Host} (a : Local) (f : Facts G) (w : Witness G Q)
    (n : order Q = 28) (e : exc Q ≤ 26) (x : V) (sx : support Q x) (d : degree Q x ≤ 9) :
    A - B*((degree Q x:Int)-8) ≤ neighbours Q (rate Q x) x +
      tri*(linkPairs Q x - 3*(degree Q x:Int)) :=
  small_of all_valid a f w n e x sx d

#print axioms small

end Erdos151.Order67.Master.Price125
