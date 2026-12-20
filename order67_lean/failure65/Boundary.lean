import order67_lean.failure65.Move
import order67_lean.failure65.Colour
import order67_lean.failure65.ShapePath
import order67_lean.failure65.Leaves

/-! The same contact bound treats twelve outsiders and the two boundary
cases of the historical eleven-position check. -/

namespace Erdos151.Order67.Failure
open Reduction Exterior41

variable {K : Host} {X : Set67} {v : V}

theorem Closed.contacts (s : Closed K X) (hv : free K X v) : 2 ≤ into K X v := by
  obtain ⟨i,j,xi,xj,ij,vi,vj⟩ := s v hv.1 hv.2
  have h : count (fun t => t = i) + count (fun t => t = j) ≤ into K X v :=
    count_disjoint_le (fun _ e => ⟨e.symm ▸ xi,e.symm ▸ vi⟩)
      (fun _ e => ⟨e.symm ▸ xj,e.symm ▸ vj⟩)
      (fun _ a b => K.loopless j (a.symm.trans b ▸ ij))
  rw [count_singleton,count_singleton] at h
  exact h

theorem Closed.total_contacts (s : Closed K X) :
    2 * (count (free K X) : Int) ≤ mass K (free K X) X := by
  rw [Int.mul_comm,← total_keep]
  apply total_le
  intro v
  by_cases hv : free K X v
  · simp only [keep,hv,if_true]
    exact Int.ofNat_le.mpr (s.contacts hv)
  · simp [keep,hv]

theorem Critical.four_boundary (m : Critical K X) (s : Closed K X)
    (b : edges (cut K X) = 4)
    (c : mass K (free K X) X ≤ 2 * (count (free K X) : Int) + 5) : False := by
  have l := leaf_count m.four m.bad m.minimal s c
  rcases four_shape m.triangle b l with ⟨a,b,c,d,sh⟩ | ⟨a,b',c',d,e,sh,_,miss,nb,nd,two⟩
  · exact m.bad (square_blue m.four m.triangle s sh)
  · have pair := pair_count m.four m.bad m.minimal s c sh.xb sh.xd sh.bd miss nb nd two
    exact m.bad (path_blue m.four m.triangle s sh pair)

theorem Critical.twelve_bound (m : Critical K X) (s : Closed K X) (few : edges K ≤ 64) :
    count (free K X) ≤ 12 ∧ (count (free K X) = 12 →
      edges K = 64 ∧ edges (cut K X) = 4 ∧ mass K (free K X) X = 24) := by
  have := m.budget
  have := s.total_contacts
  have := four_edges m.four m.triangle m.bad s
  exact ⟨by omega,fun _ => ⟨by omega,by omega,by omega⟩⟩

/-- No light-link catalogue is needed at twelve. -/
theorem Critical.eleven_bound (m : Critical K X) (s : Closed K X) (few : edges K ≤ 64) :
    count (free K X) ≤ 11 := by
  obtain ⟨le,eq⟩ := m.twelve_bound s few
  by_cases h : count (free K X) = 12
  · obtain ⟨_,b,c⟩ := eq h
    exact (m.four_boundary s b (by omega)).elim
  · omega

/-- Strict numerical target for the finite check. Only the induced
eleven-graph and its contacts enter the left side. -/
theorem Critical.frontier (m : Critical K X) (s : Closed K X)
    (few : edges K ≤ 64) (n : count (free K X) = 11) :
    edges (cut K (free K X)) + mass K (free K X) X ≤ 60 ∧
      (edges (cut K (free K X)) + mass K (free K X) X = 60 →
        edges (cut K (free K X)) ≤ 32) := by
  have := partition_edges K X
  have := four_edges m.four m.triangle m.bad s
  refine ⟨by omega,?_⟩
  intro eq
  apply Classical.byContradiction
  intro many
  exact m.four_boundary s (by omega) (by omega)

end Erdos151.Order67.Failure
