import HostPrice

/-! Entry point. The same explicit parameter works for the finite sides
and the reduction of the three-root theorem to unsigned host realization. -/
namespace Price58
open Finset

def volume (k : ℕ) := ∑ i ∈ range (k+1), (3*k+1).choose i

theorem IsCube.volume_eq {h k : ℕ} {D : Design (Finset (Fin (3*k+1))) h}
    (cube : IsCube k D) : D.S.card = volume k := by
  rw [cube.S, N_card cube.dim, ball_volume (empty_subset _), card_univ, cube.dim]
  rfl

def SideExists (h r m : ℕ) : Prop :=
  ∃ (U : Type) (_ : Fintype U) (_ : DecidableEq U) (H : Graph U) (c : U) (L : Finset U) (R : Fin 3 → Finset U),
    H.ActualPrice (r*m) h r c L R

/-- No hypothesis about the existence of an index family, no price
assumption and no finite search input. The final clause separates the
realization problem on hosts from the unconditional result on sides. -/
theorem cube_transfer (h k : ℕ) (size : 2^(32*(2*h+1)) ≤ k) :
    h < k ∧ h < volume k ∧
    (∀ m, volume k + 4 < m → SideExists h (volume k) m) ∧
    ∃ D : Design (Finset (Fin (3*k+1))) h, IsCube k D ∧ Ranked D ∧
      D.S.card = volume k ∧ ∀ m, Walk.Realised D m → Walk.Achieved h (volume k) m := by
  obtain ⟨hk,D,cube⟩ := grouped_cube_at h k size
  have rank := cube.ranked
  have eq := cube.volume_eq
  refine ⟨hk,D.large.trans_eq eq,?_,D,cube,rank,eq,?_⟩
  · rw [← eq]
    intro m large
    obtain ⟨U,fin,dec,P,⟨o⟩,tri,_⟩ := bare_model D m large
    obtain ⟨w⟩ := o.choices
    exact ⟨U,fin,dec,P.H,_,_,_,(w.price o rank tri).actual⟩
  · rw [← eq]
    rintro m ⟨U,dec,fin,G,⟨p⟩⟩
    exact ⟨U,dec,fin,G,p.target rank⟩

end Price58

#print axioms Price58.ball_volume
#print axioms Price58.cube_diameter
#print axioms Price58.cube_support
#print axioms Price58.common_N
#print axioms Price58.Majority.exact_list
#print axioms Price58.majority_list
#print axioms Price58.cube_homes
#print axioms Price58.grouped_cube_at
#print axioms Price58.unbounded_design
#print axioms Price58.Graph.repair_iff
#print axioms Price58.Graph.affordable_iff
#print axioms Price58.DoubleFive.bad
#print axioms Price58.DoubleFive.minimal
#print axioms Price58.Senders.centres
#print axioms Price58.layer_response
#print axioms Price58.Grouped.common_near
#print axioms Price58.Grouped.no_triple
#print axioms Price58.Outer.traces
#print axioms Price58.StarChoice.extend
#print axioms Price58.grouped_transfer
#print axioms Price58.unbounded_transfer
#print axioms Price58.unbounded_side
#print axioms Price58.Walk.Three.execution
#print axioms Price58.Walk.safe_bound
#print axioms Price58.Walk.Host.target
#print axioms Price58.Walk.reduction
#print axioms Price58.Walk.unbounded_host
#print axioms Price58.cube_transfer
