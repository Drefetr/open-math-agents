import order67_lean.failure65.Minimal
import order67_lean.failure65.Labels

/-! Two initial lower bounds using the unrestricted colouring of the
failing subgraph. Neither uses edge minimality. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41
open scoped Classical

variable {K : Host} {X : Set67}

private theorem red_edge (bad : ¬ Blue K X) {c : Paint} (g : Good K c) :
    ∃ p ∈ edgeList (cut K X), c p.1 p.2 = false := by
  apply Classical.byContradiction
  intro none
  apply bad
  refine ⟨c,g,?_⟩
  intro i j xi xj ij
  cases h : c i j
  · by_cases lt : i < j
    · exact (none ⟨(i,j),mem_edgeList.mpr ⟨⟨ij,xi,xj⟩,lt⟩,h⟩).elim
    · have ne : i ≠ j := fun e => K.loopless j (e ▸ ij)
      have ji : j < i :=
        Nat.lt_of_le_of_ne (Nat.le_of_not_gt lt) (fun e => ne (Fin.ext e.symm))
      exact (none ⟨(j,i),mem_edgeList.mpr ⟨⟨K.symm ij,xj,xi⟩,ji⟩,(g.1 j i).trans h⟩).elim
  · rfl

/-- A good colouring and its global interchange both fail the prescription.
The two offending edges differ even after forgetting orientation. -/
theorem Critical.prescribed_two (m : Critical K X) : 2 ≤ edges (cut K X) := by
  obtain ⟨c,g⟩ := m.colour
  have flip : Good K (fun i j => !(c i j)) := by
    refine ⟨fun i j => congrArg Bool.not (g.1 i j),?_⟩
    intro i j k ij jk ki bad
    exact g.2 i j k ij jk ki (by simpa using bad)
  obtain ⟨r,hr,red⟩ := red_edge m.bad g
  obtain ⟨b,hb,blue⟩ := red_edge m.bad flip
  have ne : r ≠ b := by
    rintro rfl
    simp [red] at blue
  rw [← edgeList_length]
  obtain ⟨i,hi⟩ := List.mem_iff_get.mp hr
  obtain ⟨j,hj⟩ := List.mem_iff_get.mp hb
  have diff : i.val ≠ j.val := fun eq =>
    ne (hi.symm.trans ((congrArg (edgeList (cut K X)).get (Fin.ext eq)).trans hj))
  omega

/-- Without a crossing, colour the triangle-free part blue and keep the
unrestricted colouring on the rest. -/
theorem Critical.crossing (m : Critical K X) : 1 ≤ mass K (free K X) X := by
  have meet : ∃ v x, ¬ X v ∧ X x ∧ K.adj v x := by
    apply Classical.byContradiction
    intro no
    have close (i j) (ij : K.adj i j) (xi : X i) : X j :=
      Classical.byContradiction fun nj => no ⟨j,i,nj,xi,K.symm ij⟩
    obtain ⟨c,g⟩ := m.colour
    let f : Paint := fun i j => if X i ∧ X j then true else c i j
    apply m.bad
    refine ⟨f,⟨?_,?_⟩,fun i j xi xj _ => if_pos ⟨xi,xj⟩⟩
    · intro i j
      simp only [f, and_comm, g.1 i j]
    · intro i j k ij jk ki bad
      by_cases xi : X i
      · exact m.triangle i j k xi (close i j ij xi) (close i k (K.symm ki) xi) ⟨ij,jk,ki⟩
      · have nj : ¬ X j := fun xj => xi (close j i (K.symm ij) xj)
        exact g.2 i j k ij jk ki (by simpa [f,xi,nj] using bad)
  obtain ⟨v,x,nv,xx,vx⟩ := meet
  have fv : free K X v := ⟨⟨x,vx⟩,nv⟩
  have pos : count (fun t => t = x) ≤ into K X v :=
    count_mono fun _ e => ⟨e.symm ▸ xx,e.symm ▸ vx⟩
  rw [count_singleton] at pos
  have h : (count (fun t => t = v) : Int) ≤ mass K (free K X) X := by
    unfold mass
    rw [← indicator]
    apply total_le
    intro t
    by_cases tv : t = v
    · subst t
      simp only [keep,fv,if_true]
      omega
    · simp only [keep,tv,if_false]
      split <;> omega
  rw [count_singleton] at h
  exact h

end Erdos151.Order67.Failure
