import order67_lean.master.StarLabelCheck28

namespace Erdos151.Order67.Master.SmallStar
open Reduction Exterior41 PathRank
open private fast fast_eq from order67_lean.pathrank.SeedSlack
open private transport_le remainder_edges from order67_lean.master.StarRemainder20

variable {Q : Host} {x y : V} {g : Group} {m : Nat}

theorem reverse_nine (lo : MinEight Q) (cov : CatalogueCover Q)
    (e : Q.adj x y) (dx : degree Q x = 8) (dy : degree Q y = 9) :
    possible (joint Q x y (fun _ => True)) (joint Q x y (fun z => degree Q z ≠ 8)) = true := by
  obtain ⟨r,hr,t,ht,b,_⟩ := cov y ⟨_,Q.symm e⟩ (by omega)
  obtain ⟨i,eq⟩ := b.onto x (Q.symm e)
  have ok := List.all_eq_true.mp incidence_ok r hr
  simp only [incidenceCheck,b.size.trans dy,show ¬ (9:Nat) = 8 by decide,if_false,if_true] at ok
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok t ht) i (List.mem_finRange i)
  have light : t.testBit i.val = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have low := (b.heavy i).mp hh
    rw [eq, dx] at low
    omega
  rw [joint_swap Q x y,joint_swap Q x y]
  simpa only [light,Bool.false_or,compatible,fast_eq,b.codegree,b.commonHeavy lo,eq] using test

theorem budget_eight (k : K4Free Q) (mi : Minimal Q) (cov : CatalogueCover Q)
    (dx : degree Q x = 8) (hi : edges Q ≤ 126) :
    edges (cut Q (PathRank.residual Q x)) ≤ 69 := by
  have sx : support Q x := WitnessCore.support_iff_degree_pos.mpr (by omega)
  have lo : MinEight Q := fun _ h => WitnessCore.minimum_degree k mi h
  obtain ⟨g,hg,m,hm,c,_⟩ := cov x sx (by omega)
  have ok := List.all_eq_true.mp incidence_ok g hg
  simp only [incidenceCheck,if_pos (c.size.trans dx)] at ok
  have bill := of_decide_eq_true (List.all_eq_true.mp ok m hm)
  have point (i : Fin g.rows.length) : eightCost g m i ≤ (degree Q (c.f i) : Int) := by
    have h := lo (c.f i) ⟨x,Q.symm (c.adj i)⟩
    by_cases dy : degree Q (c.f i) = 9
    · have good : compatible g m i = true := by
        simpa only [compatible,fast_eq,c.codegree,c.commonHeavy lo] using
          reverse_nine lo cov (c.adj i) dx dy
      unfold eightCost
      rw [if_pos good]
      split <;> omega
    unfold eightCost
    split
    · rename_i high
      have := (c.heavy i).mp high
      split <;> omega
    omega
  have pay := transport_le c (eightCost g m) (fun i => degree Q i) point
  rw [c.ordered_transfer] at bill
  have := remainder_edges Q x
  rw [twice_edges] at this
  omega

end Erdos151.Order67.Master.SmallStar
