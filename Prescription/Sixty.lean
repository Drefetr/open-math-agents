import Prescription.Census
import order67_lean.failure65.Boundary
import order67_lean.failure65.Padding

/-!
A K₄-free graph with a good unrestricted colouring that fails
a blue prescription on at most nine triangle-free positions must
have at least sixty unordered edges. The proof uses the new
ten-position classification and the existing four-edge boundary.
-/
namespace Erdos151.Prescription

open Order67 Order67.Reduction Order67.Exterior41 Order67.Failure
open scoped Classical

variable {K : Host} {X W : Set67}

theorem frame_exists (size : count W = 10) : Nonempty (Frame W) := by
  let L := (List.finRange 67).filter (fun v => decide (W v))
  have len : L.length = 10 := size
  have nd : L.Nodup := (List.nodup_finRange _).sublist List.filter_sublist
  have mem (x) : x ∈ L ↔ W x := by simp [L]
  let f (i : Pos) := L.get (Fin.cast len.symm i)
  refine ⟨f,?_,?_⟩
  · intro i j eq
    apply Fin.ext
    apply Classical.byContradiction
    intro ne
    have pw := List.pairwise_iff_getElem.mp nd
    rcases Nat.lt_or_gt_of_ne ne with h|h
    · exact pw _ _ (Fin.cast len.symm i).isLt (Fin.cast len.symm j).isLt h eq
    · exact pw _ _ (Fin.cast len.symm j).isLt (Fin.cast len.symm i).isLt h eq.symm
  · intro x
    rw [← mem]
    constructor
    · intro h
      obtain ⟨i,rfl⟩ := List.mem_iff_get.mp h
      exact ⟨Fin.cast len i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact L.get_mem _

/-- This handles up to ten free positions, retaining the earlier
64-edge budget in the exceptional tripartite case. -/
theorem ten_blue (h4 : K4Free K) (tf : NoTriangle K X) (budget : edges K ≤ 64)
    (small : count X ≤ 13) (few : count (free K X) ≤ 10) : Blue K X := by
  obtain ⟨P,n,sup,out,v,wv,iso⟩ := pad_free (by omega) few
  let W := fun i => P i ∧ i ≠ v
  have cover (i) (s : support K i) (ni : ¬ X i) : W i := ⟨sup i s ni,fun e => iso (e ▸ s)⟩
  have size : count W = 10 := by
    have hi := count_lt (S := W) (T := P) (fun _ h => h.1) wv (fun h => h.2 rfl)
    have lo := count_cover_le (S := W) (T := fun i => i = v) (U := P)
      (fun i h => (Classical.em (i = v)).elim Or.inr (fun e => .inl ⟨h,e⟩))
    rw [count_singleton] at lo
    omega
  obtain ⟨f⟩ := frame_exists size
  rcases ten_positions h4 f with ⟨p,h⟩|⟨_,_,_,_,t⟩|⟨_,_,_,_,_,_,j⟩
  · exact blue_of_rows tf cover h.good (h.rows h4 X)
  · apply Classical.byContradiction
    intro bad
    have bound := triple_base_cost h4 tf bad cover t
    rw [padded_edges cover (fun i h => out i h.1)] at bound
    omega
  · exact jay_blue h4 tf cover small j

theorem sixty (four : K4Free K) (ok : Colourable K) (tf : NoTriangle K X)
    (size : count X ≤ 9) (bad : ¬ Blue K X) : 60 ≤ edges K := by
  apply Classical.byContradiction
  intro few
  obtain ⟨J,Y,le,m,stop⟩ := reduce_fixed four ok tf bad size (by omega)
  by_cases little : count (free J Y) ≤ 10
  · exact m.bad (ten_blue m.four m.triangle m.few m.size little)
  have s := stop.resolve_left little
  have := edge_mono le
  have := m.toCritical.budget
  have := s.total_contacts
  have := four_edges m.four m.triangle m.bad s
  exact m.toCritical.four_boundary s (by omega) (by omega)

theorem sixty_ordered (four : K4Free K) (ok : Colourable K) (tf : NoTriangle K X)
    (size : count X ≤ 9) (bad : ¬ Blue K X) : 120 ≤ twice K := by
  rw [twice_edges]
  have := sixty four ok tf size bad
  omega

end Erdos151.Prescription
