import order67_lean.master.Sparse125

/-! If all four omissions are light and span four edges, each
degree-five position in the induced remainder must be a nine adjacent
to them all. An adjacent six must consequently be light. Two such
nines would have a common light set violating the pair degree bound. -/
namespace Erdos151.Order67.Master.Path125
open Reduction Exterior41 PathRank
open scoped Classical
open private degree_partition from order67_lean.pathrank.Accounting
open private Eleven.cap Eleven.completeBound Eleven.split Eleven.zeroEdges Eleven.prod
  from order67_lean.pathrank.Eleven
open private add grow from order67_lean.master.Sparse125
variable {Q H : Host} {i j v x y z : V}

theorem all_low (eight : MinEight Q) (diamond : LightDiamond Q)
    (n : count (omitted Q H) = 4) (m : 4 ≤ omittedEdges Q H)
    (light : ∀ u, omitted Q H u → degree Q u = 8)
    (si : support H i) (qi : support Q i) (low : (keptDegree Q H i : Int) ≤ 5) :
    (keptDegree Q H i : Int) = 5 ∧ degree Q i = 9 ∧ ∀ j, omitted Q H j → Q.adj i j := by
  have d := eight i qi
  have part := degree_partition Q H i
  have cap : into Q (omitted Q H) i ≤ count (omitted Q H) := count_mono fun _ h => h.1
  rw [keptDegree,inside_degree si] at low ⊢
  by_cases di : degree Q i = 8
  · have := four_lights diamond light (fun h => h.2 si) di n m
    omega
  refine ⟨by omega,by omega,?_⟩
  intro j oj
  apply Classical.byContradiction
  intro no
  have : into Q (omitted Q H) i < count (omitted Q H) :=
    count_lt (fun _ h => h.1) oj (fun h => no h.2)
  omega

private theorem next_cap (k : K4Free Q)
    (n : count (omitted Q H) = 4) (m : 4 ≤ omittedEdges Q H)
    (all : ∀ u, omitted Q H u → Q.adj i u) (ij : Q.adj i j) :
    into Q (omitted Q H) j ≤ 2 := by
  let L := omitted Q H
  let A := fun t => L t ∧ Q.adj j t
  let B := fun t => L t ∧ ¬ Q.adj j t
  obtain ⟨sz,eq⟩ := Eleven.split (A := A) (B := B) (P := L) Q
    (fun _ h => h.1) (fun _ h => h.1) (fun _ a b => b.2 a.2)
    (fun u h => (Classical.em (Q.adj j u)).imp (fun e => ⟨h,e⟩) (fun e => ⟨h,e⟩))
  have zero := Eleven.zeroEdges (Q := Q) (A := A) (fun u a t b ut =>
    k i j u t ij (all _ a.1) (all _ b.1) ⟨a.2,ut,Q.symm b.2⟩)
  have cap := Eleven.completeBound Q B
  have coll := Eleven.prod Q A B
  change count L = 4 at n
  change 4 ≤ edges (cut Q L) at m
  change count A ≤ 2
  by_cases hi : 3 ≤ count A
  · have opt : count B = 0 ∨ count B = 1 := by omega
    rcases opt with t|t <;> rw [t] at coll cap <;> omega
  omega

theorem force_middle (k : K4Free Q) (eight : MinEight Q) (diamond : LightDiamond Q)
    (n : count (omitted Q H) = 4) (m : 4 ≤ omittedEdges Q H)
    (light : ∀ u, omitted Q H u → degree Q u = 8)
    (si : support H i) (sj : support H j) (ij : Q.adj i j) (low : (keptDegree Q H i : Int) ≤ 5) :
    6 ≤ (keptDegree Q H j : Int) := by
  have all := (all_low eight diamond n m light si ⟨_,ij⟩ low).2.2
  have bd := next_cap k n m all ij
  have part := degree_partition Q H j
  have base := eight j ⟨_,Q.symm ij⟩
  rw [keptDegree,inside_degree sj]
  omega

theorem no_both_ends (k : K4Free Q) (eight : MinEight Q) (cov : CatalogueCover Q)
    (n : count (omitted Q H) = 4) (m : 4 ≤ omittedEdges Q H)
    (light : ∀ u, omitted Q H u → degree Q u = 8) (p : PathCore Q H v x y z)
    (a : (keptDegree Q H x : Int) ≤ 5) (b : (keptDegree Q H y : Int) ≤ 6)
    (c : (keptDegree Q H z : Int) ≤ 5) : False := by
  have sx : support H x := ⟨_,p.xy⟩
  have sy : support H y := ⟨_,p.yz⟩
  have sz : support H z := ⟨_,H.symm p.yz⟩
  have diamond := cov.diamond eight
  obtain ⟨_,dx,ax⟩ := all_low eight diamond n m light sx ⟨_,p.path.xy⟩ a
  obtain ⟨_,dz,az⟩ := all_low eight diamond n m light sz ⟨_,Q.symm p.path.yz⟩ c
  have bd := next_cap k n m ax p.path.xy
  have part := degree_partition Q H y
  have base := eight y ⟨_,p.path.yz⟩
  rw [keptDegree,inside_degree sy] at b
  have dy : degree Q y = 8 := by omega
  let S := add (omitted Q H) y
  have li : ∀ u, S u → degree Q u = 8 := by
    rintro u (h|rfl)
    · exact light u h
    exact dy
  have xs : ∀ u, S u → Q.adj x u := by
    rintro u (h|rfl)
    · exact ax u h
    exact p.path.xy
  have zs : ∀ u, S u → Q.adj z u := by
    rintro u (h|rfl)
    · exact az u h
    exact Q.symm p.path.yz
  have cap := Eleven.cap Q S S 2 (by
    intro i si
    have bound := cov.pair eight i x z (li _ si) (by omega) (by omega) p.path.ne
      (Q.symm (xs _ si)) (Q.symm (zs _ si))
    exact Nat.le_trans (count_mono fun u h => ⟨h.2,xs u h.1,zs u h.1,li u h.1⟩) bound)
  obtain ⟨size,g⟩ := grow Q (L := omitted Q H) (i := y) (fun h => h.2 sy)
  rw [mass_eq] at cap
  unfold S at cap
  unfold omittedEdges at m
  omega

end Erdos151.Order67.Master.Path125
