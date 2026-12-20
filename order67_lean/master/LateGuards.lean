import order67_lean.master.LateScreen
import order67_lean.master.LateFive
import order67_lean.master.LateForbidden

/-! Supply the two mandatory large-position tests of the seed generator.
The mixed test is read from a chart at the opposite nine. -/
namespace Erdos151.Order67.Master.Joint
open Reduction Exterior41 PathRank R13
open scoped Classical

variable {Q : Host} {x y : V} {n : Nat} {L : Link n}

theorem mixed (p : SeedAdmission Q) (xy : Q.adj x y) (dx : degree Q x = 8) (dy : degree Q y = 9) :
    ¬ denied (count (shared Q x y)) (count fun z => shared Q x y z ∧ 9 ≤ degree Q z) := by
  obtain ⟨g,hg,m,hm,a,_⟩ := p y ⟨x,Q.symm xy⟩ (by omega)
  obtain ⟨i,rfl⟩ := a.onto x (Q.symm xy)
  have get := List.all_eq_true.mp checks9 g hg
  have len := a.size.trans dy
  rw [test9,show (g.rows.length != 9) = false by rw [len];rfl,Bool.false_or] at get
  have h := List.all_eq_true.mp (List.all_eq_true.mp get m hm) i (List.mem_finRange i)
  have no : ¬ m.testBit i.val = true := by rw [a.heavy];omega
  have code : bits g.rows.length (g.rows.get i) = count (shared Q (a.f i) y) := by
    rw [bits,List.countP_eq_length_filter,← List.length_map (f := a.f)]
    apply List.Perm.length_eq
    apply a.perm _ _ (fun _ t => t.2)
    intro j
    simp only [a.row,shared,a.adj,and_true]
  have big : bits g.rows.length (g.rows.get i &&& m) =
      count (fun z => shared Q (a.f i) y z ∧ 9 ≤ degree Q z) := by
    rw [bits,List.countP_eq_length_filter,← List.length_map (f := a.f)]
    apply List.Perm.length_eq
    apply a.perm _ _ (fun _ t => t.1.2)
    intro j
    simp only [Nat.testBit_and,Bool.and_eq_true,a.row,a.heavy,shared,a.adj,and_true]
  rw [← code,← big]
  have v := of_decide_eq_true ((Bool.or_eq_true _ _).mp h |>.resolve_left no)
  exact v

def Guard (L : Link n) :=
  (n = 8 → ∀ i, L.w i = 1 → ¬ denied (count (L.adj i))
    (count fun j => L.adj i j ∧ 1 ≤ L.w j)) ∧
  (n = 9 → ∀ i, L.w i = 1 → count (L.adj i) ≤ 4)

theorem guards (a : Numbering Q x L) (k : K4Free Q) (m : Minimal Q)
    (p : SeedAdmission Q) : Guard L := by
  constructor
  · intro e i d
    have h : Image a (fun z => shared Q x (a.f i) z ∧ 9 ≤ degree Q z)
        (fun j => L.adj i j ∧ 1 ≤ L.w j) := by
      refine ⟨fun _ hz => hz.1.1,fun j => and_congr ((a.neighbours i).2 j) ?_⟩
      rw [a.label]
      omega
    rw [← (a.neighbours i).card,← h.card]
    exact mixed p (a.adj i) (a.size.trans e) (by rw [a.label,d])
  intro e i d
  rw [← (a.neighbours i).card]
  exact nineFive k m (a.adj i) (a.size.trans e) (by rw [a.label,d])

end Erdos151.Order67.Master.Joint
