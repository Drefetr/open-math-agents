import Order67G11TenRootClip

/-! On thirteen zeros, the vertices of complementary degree eight
induce a triangle-free subgraph of the complement. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z i j : Fin 67}

namespace Root
variable (R : Root G x)
include R

theorem common_three (hz : z ∈ Z G x) (hi : i ∈ link G x z) :
    (link G x z ∩ link G x i).card ≤ 3 := by
  apply R.clique_bound
  intro a ha b hb ab
  by_contra no
  have h1 := mem_link.mp hi
  have h2 := mem_link.mp (mem_inter.mp ha).1
  have h3 := mem_link.mp (mem_inter.mp hb).1
  have h4 := mem_link.mp (mem_inter.mp ha).2
  have h5 := mem_link.mp (mem_inter.mp hb).2
  have ind := independent_join (pair_independent h1.2.2) (pair_independent no)
    (fun u hu v hv => by
      rcases mem_insert.mp hu with rfl|h <;> rcases mem_insert.mp hv with rfl|k
      · exact h2.2.2
      · rw [mem_singleton] at k; exact k.symm ▸ h3.2.2
      · rw [mem_singleton] at h; exact h.symm ▸ h4.2.2
      · rw [mem_singleton] at h k; exact h.symm ▸ k.symm ▸ h5.2.2)
  have sub : ({z,i} ∪ {a,b} : Finset (Fin 67)) ⊆ Z G x :=
    union_subset (insert_subset hz (singleton_subset_iff.mpr h1.2.1))
      (insert_subset h2.2.1 (singleton_subset_iff.mpr h3.2.1))
  have dis : Disjoint ({z,i} : Finset (Fin 67)) {a,b} := by
    apply Finset.disjoint_left.mpr
    intro u hu hv
    simp only [mem_insert,mem_singleton] at hu hv
    rcases hu with rfl|rfl <;> rcases hv with e|e
    · exact h2.1 e.symm
    · exact h3.1 e.symm
    · exact h4.1 e.symm
    · exact h5.1 e.symm
  have lim := R.cap _ (R.join Subset.rfl ind (fun _ hu _ hv => zero_contact hu (sub hv)))
  rw [card_union_of_disjoint ((disjoint_Z G x).mono_right sub),card_S,R.d,
    card_union_of_disjoint dis,card_eq_two.mpr ⟨z,i,h1.1.symm,rfl⟩,card_eq_two.mpr ⟨a,b,ab,rfl⟩] at lim
  omega

theorem full_links (n : (Z G x).card = 13) (hz : z ∈ Z G x)
    (hi : i ∈ link G x z) (eight : h G x z = 8) (big : h G x i = 8) :
    Z G x \ link G x z ⊆ link G x i := by
  have lim := R.common_three hz hi
  have card := card_union_add_card_inter (link G x z) (link G x i)
  unfold h at eight big
  have all : link G x z ∪ link G x i = Z G x := eq_of_subset_of_card_le
    (union_subset (link_subset _ _ _) (link_subset _ _ _)) (by omega)
  intro u hu
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hu
  rw [← all] at ha
  exact (mem_union.mp ha).resolve_left hb

theorem eight_lim (n : (Z G x).card = 13) (hz : z ∈ Z G x) (eight : h G x z = 8) :
    ((link G x z).filter (fun u => h G x u = 8)).card ≤ 3 := by
  apply R.clique_bound
  intro i hi j hj ne
  by_contra no
  obtain ⟨iz,ii⟩ := mem_filter.mp hi
  obtain ⟨jz,jj⟩ := mem_filter.mp hj
  have b := R.common_three (link_subset _ _ _ iz)
    (mem_link.mpr ⟨ne.symm,link_subset _ _ _ jz,no⟩)
  have l := (card_le_card (subset_inter (R.full_links n hz iz eight ii)
    (R.full_links n hz jz eight jj))).trans b
  rw [card_sdiff_of_subset (link_subset G x z),n] at l
  unfold h at eight
  omega

theorem total_eight (n : (Z G x).card = 13) (hz : z ∈ Z G x) (eight : h G x z = 8) :
    ((Z G x).filter (fun u => h G x u = 8)).card ≤ 6 := by
  let f := fun u => h G x u = 8
  let M := Z G x \ link G x z
  have dec : Z G x = M ∪ link G x z := (sdiff_union_of_subset (link_subset _ _ _)).symm
  have all : ((Z G x).filter f).card ≤ (M.filter f).card + ((link G x z).filter f).card := by
    rw [dec,filter_union]
    exact card_union_le _ _
  rcases ((link G x z).filter f).eq_empty_or_nonempty with em|ex
  · have a := card_le_card (show M.filter f ⊆ M from filter_subset _ _)
    have m : M.card = 5 := by unfold M; rw [card_sdiff_of_subset (link_subset _ _ _),n]; unfold h at eight; omega
    rw [em,card_empty] at all
    exact all.trans (by omega)
  obtain ⟨i,hi⟩ := ex
  obtain ⟨iz,ii⟩ := mem_filter.mp hi
  have right := R.eight_lim n hz eight
  have left := (card_le_card (filter_subset_filter f (R.full_links n hz iz eight ii))).trans
    (R.eight_lim n (link_subset _ _ _ iz) ii)
  exact all.trans (Nat.add_le_add left right)

end Root

end Erdos151.Order67.G11.PureAnchor.Ten
