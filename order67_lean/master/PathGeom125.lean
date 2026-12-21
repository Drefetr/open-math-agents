import order67_lean.master.AllFour125
import order67_lean.master.Shape125

/-! Reduction of the small-loss cases to the two light-link bounds. -/
namespace Erdos151.Order67.Master.Path125
open Reduction Exterior41 PathRank
open scoped Classical
open private Eleven.split Eleven.pick Eleven.zero Eleven.prod Eleven.completeBound
  from order67_lean.pathrank.Eleven
open private Relaxed28.light from order67_lean.master.Relaxed28Path
variable {Q H : Host} {v x y z : V}

private def lightsIn (Q H : Host) : Set67 := fun i => omitted Q H i ∧ degree Q i = 8
private def largeIn (Q H : Host) : Set67 := fun i => omitted Q H i ∧ 9 ≤ degree Q i

private theorem split_light (eight : MinEight Q) (H : Host) :
    count (omitted Q H) = count (lightsIn Q H) + omittedHeavy Q H ∧
    omittedEdges Q H = edges (cut Q (lightsIn Q H)) + edges (cut Q (largeIn Q H)) +
      mass Q (largeIn Q H) (lightsIn Q H) := by
  rw [mass_symm]
  exact Eleven.split (A := lightsIn Q H) (B := largeIn Q H) Q (fun _ h => h.1) (fun _ h => h.1) (fun i a b => by
    have := a.2
    have := b.2
    omega) (fun i h => by
      have := eight i h.1
      by_cases d : degree Q i = 8
      · exact .inl ⟨h,d⟩
      exact .inr ⟨h,by omega⟩)

private theorem single (eight : MinEight Q) (one : omittedHeavy Q H = 1) :
    ∃ t, omitted Q H t ∧ 9 ≤ degree Q t ∧
      (∀ i, omitted Q H i → lightsIn Q H i ∨ i = t) ∧
      omittedEdges Q H = edges (cut Q (lightsIn Q H)) + into Q (lightsIn Q H) t := by
  let L := lightsIn Q H
  let R := largeIn Q H
  have eq := (split_light eight H).2
  change count R = 1 at one
  obtain ⟨t,S,rt,_,_,sn,se,sm,_⟩ := Eleven.pick Q R L (by omega)
  obtain ⟨ze,zm,zd⟩ := Eleven.zero Q S L (by omega)
  rw [zd] at se
  refine ⟨t,rt.1,rt.2,?_,?_⟩
  · intro i oi
    have := eight i oi.1
    by_cases small : degree Q i = 8
    · exact .inl ⟨oi,small⟩
    exact .inr (Exterior41.one (A := R) (by omega) ⟨oi,by omega⟩ rt)
  unfold R at se sm
  unfold L at sm zm
  omega

private theorem zero_omitted (eight : MinEight Q) (cov : CatalogueCover Q)
    (n : count (omitted Q H) = 4) (m : 4 ≤ omittedEdges Q H) (h : omittedHeavy Q H = 0)
    (k : K4Free Q) (p : PathCore Q H v x y z) :
    Four (keptDegree Q H x) (keptDegree Q H y) (keptDegree Q H z) := by
  have sx : support H x := ⟨_,p.xy⟩
  have sy : support H y := ⟨_,p.yz⟩
  have sz : support H z := ⟨_,H.symm p.yz⟩
  have light i (o : omitted Q H i) := Relaxed28.light eight o h
  have diamond := cov.diamond eight
  refine ⟨?_,force_middle k eight diamond n m light sx sy p.path.xy,
    force_middle k eight diamond n m light sz sy (Q.symm p.path.yz),?_⟩
  · by_cases small : (keptDegree Q H y : Int) ≤ 5
    · exact Int.le_of_eq (all_low eight diamond n m light sy ⟨_,p.path.yz⟩ small).1.symm
    omega
  intro a c
  apply Int.le_of_not_gt
  intro b
  exact no_both_ends k eight cov n m light p a (by omega) c

private theorem one_omitted (eight : MinEight Q) (cov : CatalogueCover Q)
    (n : count (omitted Q H) = 4) (m : 5 ≤ omittedEdges Q H) (h : omittedHeavy Q H = 1)
    (eq : omittedExcess Q H = (omittedHeavy Q H : Int))
    (k : K4Free Q) (p : PathCore Q H v x y z) :
    Four (keptDegree Q H x) (keptDegree Q H y) (keptDegree Q H z) := by
  have sx : support H x := ⟨_,p.xy⟩
  have sy : support H y := ⟨_,p.yz⟩
  have sz : support H z := ⟨_,H.symm p.yz⟩
  have qx : support Q x := ⟨_,p.path.xy⟩
  have qy : support Q y := ⟨_,p.path.yz⟩
  have qz : support Q z := ⟨_,Q.symm p.path.yz⟩
  obtain ⟨t,ot,d,skip,price⟩ := single eight h
  have dt := nine_of_tight eight ot d eq
  have sn := (split_light eight H).1
  have l : count (lightsIn Q H) = 3 := by omega
  have pair {i j : V} := no_two_low (i := i) (j := j) k eight cov n m l (fun _ h => h.1)
    (fun _ h => h.2) skip dt (by omega)
  refine ⟨?_,?_,?_,?_⟩
  · by_cases small : (keptDegree Q H y : Int) ≤ 5
    · exact Int.le_of_eq (one_low k eight cov n m l (fun _ h => h.1) (fun _ h => h.2)
        skip (by omega) sy qy small).1.symm
    omega
  · intro a
    apply Int.le_of_not_gt
    intro b
    exact pair sx qx sy qy (fun e => H.loopless y (e ▸ p.xy)) a (by omega)
  · intro c
    apply Int.le_of_not_gt
    intro b
    exact pair sz qz sy qy (fun e => H.loopless y (e ▸ p.yz)) c (by omega)
  intro a c
  exact (pair sx qx sz qz p.path.ne a c).elim

private theorem light_cap (eight : MinEight Q) (cov : CatalogueCover Q)
    (sz : 4 ≤ count (omitted Q H)) (h : omittedHeavy Q H = 0) :
    4 * omittedEdges Q H ≤ (count (omitted Q H) : Int) * count (omitted Q H) :=
  light_edges (cov.diamond eight) (fun _ u => Relaxed28.light eight u h) sz

theorem at_four (k : K4Free Q) (eight : MinEight Q) (cov : CatalogueCover Q)
    (p : PathCore Q H v x y z) (n : count (omitted Q H) = 4) :
    24 ≤ loss Q H ∧ (loss Q H ≤ 25 →
      Four (keptDegree Q H x) (keptDegree Q H y) (keptDegree Q H z)) := by
  have tur := omitted_turan k H
  rw [n] at tur
  have base := omitted_internal eight H
  by_cases none : omittedHeavy Q H = 0
  · have light := light_cap eight cov (by omega) none
    rw [n] at light
    exact ⟨by omega,fun b => zero_omitted eight cov n (by omega) none k p⟩
  refine ⟨by omega,fun b => one_omitted eight cov n (by omega) (by omega) ?_ k p⟩
  unfold loss at b base
  omega

theorem at_five (k : K4Free Q) (eight : MinEight Q) (cov : CatalogueCover Q)
    (p : PathCore Q H v x y z) (n : count (omitted Q H) = 5) :
    26 ≤ loss Q H ∧ (loss Q H ≤ 27 → 5 ≤ (keptDegree Q H y : Int)) := by
  have tur := omitted_turan k H
  rw [n] at tur
  have base := omitted_internal eight H
  by_cases none : omittedHeavy Q H = 0
  · have light := light_cap eight cov (by omega) none
    rw [n] at light
    exact ⟨by omega,by intro; omega⟩
  refine ⟨by omega,?_⟩
  intro b
  obtain ⟨t,_,_,skip,price⟩ := single eight (show omittedHeavy Q H = 1 by omega)
  have sn := (split_light eight H).1
  have l : count (lightsIn Q H) = 4 := by omega
  have cap : into Q (lightsIn Q H) t ≤ count (lightsIn Q H) := count_mono fun _ h => h.1
  exact five_one k eight (cov.diamond eight) n (by omega) l (fun _ h => h.1) (fun _ h => h.2)
    skip (by omega) ⟨_,p.yz⟩ ⟨_,p.path.yz⟩

theorem at_many (k : K4Free Q) (eight : MinEight Q) (cov : CatalogueCover Q)
    (lo : 6 ≤ count (omitted Q H)) (hi : count (omitted Q H) ≤ 8) : 28 ≤ loss Q H := by
  have tur := omitted_turan k H
  have base := omitted_internal eight H
  have opts : count (omitted Q H) = 6 ∨ count (omitted Q H) = 7 ∨
      count (omitted Q H) = 8 := by omega
  by_cases none : omittedHeavy Q H = 0
  · have light := light_cap eight cov (by omega) none
    rcases opts with t|t|t <;> rw [t] at light <;> omega
  by_cases one : omittedHeavy Q H = 1
  · obtain ⟨t,_,_,_,price⟩ := single eight one
    have sn := (split_light eight H).1
    have cap : into Q (lightsIn Q H) t ≤ count (lightsIn Q H) := count_mono fun _ h => h.1
    have bd := light_edges (P := lightsIn Q H) (cov.diamond eight) (fun _ h => h.2) (by omega)
    have small : count (lightsIn Q H) = 5 ∨ count (lightsIn Q H) = 6 ∨
        count (lightsIn Q H) = 7 := by omega
    rcases small with t|t|t <;> rw [t] at bd <;> omega
  rcases opts with t|t|t <;> rw [t] at tur
  · omega
  · omega
  apply Int.le_of_not_gt
  intro low
  obtain ⟨sn,price⟩ := split_light eight H
  have two : omittedHeavy Q H = 2 := by omega
  have tight : omittedExcess Q H = (omittedHeavy Q H : Int) := by
    unfold loss at low base
    omega
  have bound := dense_six (L := lightsIn Q H) (R := largeIn Q H) eight cov (fun _ h => h.2)
    (fun _ h => nine_of_tight eight h.1 h.2 tight) two (by omega)
  omega

end Erdos151.Order67.Master.Path125
