import CubeBase
import PriceIndex

/-! The distance threshold on the binary cube and its two kinds of neighbourhoods.
All finsets below use actual coordinate sets, with no ordering on the ground type. -/
namespace Price58
open Finset
open scoped symmDiff

variable {α : Type} [DecidableEq α]

theorem dist_count (x y : Finset α) :
    dist x y + 2 * (x ∩ y).card = x.card + y.card := by
  have h := card_sdiff_add_card_inter x y
  have g := card_sdiff_add_card_inter y x
  rw [inter_comm] at g
  have hd : Disjoint (x \ y) (y \ x) :=
    disjoint_left.mpr fun _ hx hy => (mem_sdiff.mp hx).2 (mem_sdiff.mp hy).1
  rw [dist, Finset.symmDiff_def, card_union_of_disjoint hd]
  omega

theorem dist_tri (x y z : Finset α) : dist x z ≤ dist x y + dist y z := by
  have h : x ∆ z ⊆ (x ∆ y) ∪ (y ∆ z) := by
    intro i hi
    simp only [mem_union, mem_symmDiff] at *
    tauto
  exact (card_le_card h).trans (card_union_le _ _)

theorem dist_sub {x y : Finset α} (h : x ⊆ y) : dist x y + x.card = y.card := by
  have := dist_count x y
  rw [inter_eq_left.mpr h] at this
  omega

theorem halfway {x y : Finset α} {k : ℕ} (h : dist x y ≤ 2*k) :
    ∃ z, dist z x ≤ k ∧ dist z y ≤ k := by
  obtain ⟨u, -, hu, cu⟩ := exists_subsuperset_card_eq (empty_subset (x ∆ y))
    (by simp : (∅ : Finset α).card ≤ min k (dist x y)) (min_le_right _ _)
  have a := dist_sub hu
  change dist u (x ∆ y) + u.card = dist x y at a
  have hx : (∅ : Finset α) ∆ x = x := by simp [Finset.symmDiff_def]
  have hy : (x ∆ y) ∆ x = y := by
    ext
    simp only [mem_symmDiff]
    tauto
  have ax := dist_translate u ∅ x
  rw [hx, dist_empty] at ax
  have ay := dist_translate u (x ∆ y) x
  rw [hy] at ay
  exact ⟨u ∆ x, by omega, by omega⟩

variable [Fintype α] {k : ℕ}

def opposite (x : Finset α) : Finset α := univ \ x

theorem opposite_flip (x : Finset α) : opposite (opposite x) = x := by
  simp [opposite]

theorem dist_opposite (x y : Finset α) :
    dist (opposite x) y + dist x y = Fintype.card α := by
  have hh : opposite x ∆ y = univ \ (x ∆ y) := by
    ext
    simp only [opposite, mem_symmDiff, mem_sdiff, mem_univ, true_and]
    tauto
  rw [dist, dist, hh, card_sdiff_add_card_eq_card (subset_univ _), card_univ]

def cubeN (k : ℕ) (v : Finset α) : Finset (Finset α) :=
  univ.filter (fun y => 2*k < dist y v)

theorem mem_N {x v : Finset α} : x ∈ cubeN k v ↔ 2*k < dist x v := by simp [cubeN]

theorem N_symm (k : ℕ) (x y : Finset α) : x ∈ cubeN k y ↔ y ∈ cubeN k x := by
  rw [mem_N, mem_N, dist_comm]

theorem N_zero (x : Finset α) : x ∈ cubeN k ∅ ↔ 2*k < x.card := by
  rw [mem_N, dist_empty]

variable (dim : Fintype.card α = 3*k+1)
include dim

theorem N_ball (v : Finset α) : cubeN k v = ball univ k (opposite v) := by
  ext y
  rw [mem_N, mem_ball, and_iff_right (subset_univ _), dist_comm y (opposite v), dist_comm y v]
  have := dist_opposite v y
  omega

theorem N_card (v : Finset α) :
    (cubeN k v).card = (ball (univ : Finset α) k ∅).card := by
  rw [N_ball dim, card_ball (subset_univ _)]

theorem N_free {v x y : Finset α} (hx : x ∈ cubeN k v) (hy : y ∈ cubeN k v) :
    dist x y ≤ 2*k := by
  rw [N_ball dim, mem_ball] at hx hy
  have := dist_tri x (opposite v) y
  rw [dist_comm (opposite v) y] at this
  omega

theorem common_N {x y : Finset α} (h : y ∉ cubeN k x) :
    ∃ z, z ∈ cubeN k x ∧ z ∈ cubeN k y := by
  obtain ⟨z,hx,hy⟩ := halfway (x := y) (y := x) (le_of_not_gt (mt mem_N.mpr h))
  have ha := dist_opposite z x
  have hb := dist_opposite z y
  exact ⟨opposite z, mem_N.mpr (by omega), mem_N.mpr (by omega)⟩

theorem N_large (hk : 1 ≤ k) : k < (cubeN k (∅ : Finset α)).card := by
  rw [N_card dim]
  apply lt_of_lt_of_le (show k < (univ : Finset α).card by rw [card_univ]; omega)
  refine card_le_card_of_injOn (fun x => {x}) ?_ ?_
  · intro i _
    exact mem_ball.mpr ⟨subset_univ _, by simpa using hk⟩
  · intro i _ j _ hij
    simpa using hij

theorem N_opposite {u v : Finset α} : opposite u ∈ cubeN k v ↔ dist u v ≤ k := by
  rw [mem_N]
  have := dist_opposite u v
  omega

theorem N_top {v : Finset α} (hv : v.card = 2*k) (hk : 1 ≤ k) :
    univ ∉ cubeN k v := by
  have ht := dist_sub (subset_univ v)
  rw [card_univ, dist_comm] at ht
  rw [mem_N]
  omega

/-- On a selected neighbourhood the possible omissions are *exactly*
the k-subsets of its centre. -/
theorem N_boundary {v u : Finset α} (hv : v.card = 2*k) (hu : u.card ≤ k) :
    opposite u ∈ cubeN k v ↔ u.card = k ∧ u ⊆ v := by
  rw [N_opposite dim]
  constructor
  · intro h
    have hc := dist_count u v
    have hi := card_le_card (inter_subset_left (s₁ := u) (s₂ := v))
    have eq : u ∩ v = u := eq_of_subset_of_card_le inter_subset_left (by omega)
    exact ⟨by omega, inter_eq_left.mp eq⟩
  · rintro ⟨hc,hs⟩
    have := dist_sub hs
    omega

end Price58
