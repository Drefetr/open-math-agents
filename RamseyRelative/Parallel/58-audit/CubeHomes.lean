import CubeGeometry

/-! Reassign layers outside a transversal to one common home. This is
necessary for the cube because two distinct ordinary neighbourhoods
intersect in an even number of points. -/

namespace Price58
open Finset

variable {α : Type} [DecidableEq α] {k : ℕ} {V : Finset (Finset α)}

/-- Select one difference coordinate for each rival centre, then fill to k. -/
theorem private_omissions (bound : V.card ≤ k) (wt : ∀ v ∈ V, v.card = 2*k)
    {w : Finset α} (hw : w.card = 2*k) :
    ∃ u ⊆ w, u.card = k ∧ ∀ v ∈ V, u ⊆ v → w = v := by
  let rivals := V.erase w
  have diff (v : ↥rivals) : ∃ a ∈ w, a ∉ v.val := by
    obtain ⟨ne, hv⟩ := mem_erase.mp v.property
    exact not_subset.mp fun inc => ne (eq_of_subset_of_card_le inc
      (by rw [wt _ hv, hw])).symm
  let pick := fun v : ↥rivals => Classical.choose (diff v)
  let core := rivals.attach.image pick
  have sub : core ⊆ w := by
    intro x hx
    obtain ⟨v, -, rfl⟩ := mem_image.mp hx
    exact (Classical.choose_spec (diff v)).1
  have size : core.card ≤ k := by
    refine card_image_le.trans ?_
    rw [card_attach]
    exact (card_le_card (erase_subset _ _)).trans bound
  obtain ⟨u,hc,hu,cu⟩ := exists_subsuperset_card_eq sub size (by omega)
  refine ⟨u,hu,cu,?_⟩
  intro v hv huv
  by_contra he
  let j : ↥rivals := ⟨v, mem_erase.mpr ⟨Ne.symm he,hv⟩⟩
  exact (Classical.choose_spec (diff j)).2 (huv (hc (mem_image_of_mem pick (mem_attach _ j))))

variable [Fintype α]
variable (dim : Fintype.card α = 3*k+1)
include dim

/-- Even an unselected boundary centre has a point of S private against
all the selected centres other than itself. -/
theorem boundary_point (bound : V.card ≤ k) (wt : ∀ v ∈ V, v.card = 2*k)
    {w : Finset α} (hw : w.card = 2*k) :
    ∃ i ∈ cubeN k (∅ : Finset α), i ∈ cubeN k w ∧
      ∀ v ∈ V, i ∈ cubeN k v → w = v := by
  obtain ⟨u,hu,cu,hp⟩ := private_omissions bound wt hw
  refine ⟨opposite u, (N_opposite dim).2 (by simp [cu]),
    (N_boundary dim hw cu.le).2 ⟨cu,hu⟩, ?_⟩
  exact fun v hv h => hp v hv ((N_boundary dim (wt v hv) cu.le).1 h).2

theorem interior_point (hk : 1 ≤ k) (wt : ∀ v ∈ V, v.card = 2*k)
    {w : Finset α} (hw : w.card < 2*k) :
    ∃ i ∈ cubeN k (∅ : Finset α), i ∈ cubeN k w ∧ ∀ v ∈ V, i ∉ cubeN k v := by
  obtain ⟨u,hu,cu⟩ := exists_subset_card_eq (min_le_right (k-1) w.card)
  have cu' : u.card < k := by omega
  refine ⟨opposite u, (N_opposite dim).2 (by rw [dist_empty]; omega),
    (N_opposite dim).2 (by have := dist_sub hu; omega), ?_⟩
  intro v hv mem
  have := ((N_boundary dim (wt v hv) cu'.le).1 mem).1
  omega

/-- The domain of the home map is unchanged. A non-retained layer is
sent to the full label, outside all selected neighbourhoods. -/
theorem cube_homes (hk : 1 ≤ k) (bound : V.card ≤ k) (wt : ∀ v ∈ V, v.card = 2*k) :
    ∃ f : Finset α → Finset α,
      (∀ i ∈ cubeN k (∅ : Finset α), f i ∈ cubeN k ∅) ∧
      (∀ w : Finset α, w.card ≤ 2*k → ∃ i ∈ cubeN k ∅, f i ∈ cubeN k w) ∧
      ∀ v ∈ V, ∃ i ∈ cubeN k ∅, f i ∈ cubeN k v ∧
        ∀ j ∈ cubeN k ∅, f j ∈ cubeN k v → j = i := by
  classical
  have choosePt (v : ↥V) := boundary_point dim bound wt (wt v v.property)
  let pt (v : ↥V) := Classical.choose (choosePt v)
  have good (v : ↥V) : pt v ∈ cubeN k ∅ ∧ pt v ∈ cubeN k v.val ∧
      ∀ w ∈ V, pt v ∈ cubeN k w → v.val = w :=
    Classical.choose_spec (choosePt v)
  let keep := fun i : Finset α => ∀ v : ↥V, i ∈ cubeN k v.val → i = pt v
  let f := fun i : Finset α => if keep i then i else univ
  have fixed (i : Finset α) (hi : keep i) : f i = i := if_pos hi
  refine ⟨f, ?_, ?_, ?_⟩
  · intro i hi
    by_cases h : keep i
    · rwa [fixed _ h]
    · rw [show f i = univ from if_neg h, N_zero, card_univ]; omega
  · intro w cw
    by_cases hv : w ∈ V
    · let v : ↥V := ⟨w,hv⟩
      have kept : keep (pt v) := by
        intro u hu
        exact congrArg pt (Subtype.ext ((good v).2.2 _ u.property hu))
      exact ⟨pt v, (good v).1, (fixed _ kept).symm ▸ (good v).2.1⟩
    obtain ⟨i,hi,iw,privatePt⟩ : ∃ i ∈ cubeN k (∅ : Finset α), i ∈ cubeN k w ∧
        ∀ v ∈ V, i ∉ cubeN k v := by
      rcases cw.eq_or_lt with eq | lt
      · obtain ⟨i,hi,iw,only⟩ := boundary_point dim bound wt eq
        exact ⟨i,hi,iw,fun v mem h => hv ((only v mem h).symm ▸ mem)⟩
      · exact interior_point dim hk wt lt
    have kept : keep i := fun v h => False.elim (privatePt _ v.property h)
    exact ⟨i,hi,by rwa [fixed _ kept]⟩
  · intro w hw
    let v : ↥V := ⟨w,hw⟩
    have kept : keep (pt v) := by
      intro u hu
      exact congrArg pt (Subtype.ext ((good v).2.2 _ u.property hu))
    refine ⟨pt v,(good v).1,by rw [fixed _ kept]; exact (good v).2.1,?_⟩
    intro j _ hj
    by_cases h : keep j
    · rw [fixed _ h] at hj
      exact h v hj
    · rw [show f j = univ from if_neg h] at hj
      exact (N_top dim (wt _ hw) hk hj).elim

end Price58
