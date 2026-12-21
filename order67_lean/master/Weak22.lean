import order67_lean.master.Starts22

/-! A verified nine-bit witness gives a one-exception split on every
subgraph of the link after the specified vertex has been removed. -/
namespace Erdos151.Order67.Master.NineStart
open Reduction Exterior41 PathRank
open private full from order67_lean.master.Start20
variable {Q H : Host} {x : V} {g : Group} {m w : Nat} {i : Fin g.rows.length}

private theorem monochromatic (d : degree Q x = 9) (a : Chart Q x g m)
    (ok : weak g i w = true) (j k : Fin g.rows.length) (ji : j ≠ i) (ki : k ≠ i)
    (edge : Q.adj (a.f j) (a.f k)) (eq : w.testBit j.val = w.testBit k.val) :
    (2^j.val ||| 2^k.val : Nat) = w >>> 9 := by
  have yi : k.val ≠ i.val := fun h => ki (Fin.ext h)
  have hit : (same g i j w).testBit k.val = true := by
    have e := (a.row j k).mpr edge
    cases h : w.testBit k.val <;>
      simp [same,eq,h,full d a k,Ne.symm yi] <;> exact e
  rw [weak,Bool.and_eq_true] at ok
  have row := List.all_eq_true.mp ok.2 j (List.mem_finRange _)
  simp only [ji,decide_false,Bool.false_or,Bool.or_eq_true,beq_iff_eq] at row
  rcases row with zero|rest
  · simp [zero] at hit
  have pair := List.all_eq_true.mp rest k (List.mem_finRange _)
  simpa only [hit,Bool.not_true,Bool.false_or,beq_iff_eq] using pair

private theorem same_pair {j k p q : Fin g.rows.length} (jk : j ≠ k)
    (eq : (2^j.val ||| 2^k.val : Nat) = (2^p.val ||| 2^q.val : Nat)) :
    j = p ∧ k = q ∨ j = q ∧ k = p := by
  have hj := congrArg (fun n : Nat => n.testBit j.val) eq
  have hk := congrArg (fun n : Nat => n.testBit k.val) eq
  simp only [Nat.testBit_or,Nat.testBit_two_pow,decide_true,Bool.true_or,
    Bool.or_true,eq_comm (a := true),Bool.or_eq_true,decide_eq_true_eq] at hj hk
  omega

theorem split_after (d : degree Q x = 9) (a : Chart Q x g m)
    (ok : weak g i w = true) (sub : Sub H (minus Q (a.f i))) :
    WitnessCore.Split H (H.adj x) := by
  classical
  let colour (y : V) := decide (∃ j, a.f j = y ∧ w.testBit j.val = true)
  have get (j : Fin g.rows.length) : colour (a.f j) = w.testBit j.val := by
    apply Bool.eq_iff_iff.mpr
    simp only [colour,decide_eq_true_eq]
    constructor
    · rintro ⟨k,e,b⟩
      exact a.inj e ▸ b
    exact fun h => ⟨j,rfl,h⟩
  refine ⟨colour,?_⟩
  intro y z u v hy hz yz cyz hu hv uv cuv
  obtain ⟨j,rfl⟩ := a.onto _ (sub hy).1
  obtain ⟨k,rfl⟩ := a.onto _ (sub hz).1
  obtain ⟨p,rfl⟩ := a.onto _ (sub hu).1
  obtain ⟨q,rfl⟩ := a.onto _ (sub hv).1
  rw [get,get] at cyz cuv
  have one := monochromatic d a ok j k (fun e => (sub hy).2.2 (congrArg a.f e))
    (fun e => (sub hz).2.2 (congrArg a.f e)) (sub yz).1 cyz
  have two := monochromatic d a ok p q (fun e => (sub hu).2.2 (congrArg a.f e))
    (fun e => (sub hv).2.2 (congrArg a.f e)) (sub uv).1 cuv
  have diff : j ≠ k := by rintro rfl; exact H.loopless _ yz
  rcases same_pair diff (one.trans two.symm) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl ⟨rfl,rfl⟩
  exact .inr ⟨rfl,rfl⟩

end Erdos151.Order67.Master.NineStart
