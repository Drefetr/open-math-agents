import Order67G11TenRootSmallBase

/-! A sharp small-order weight estimate, retaining any prescribed
excess anchor incidences on a subset of the multiply covered vertices. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten.SmallInfo
open Finset SimpleGraph TriangleSeven
open scoped Classical
local notation "V" => Fin 67

variable {G : SimpleGraph V} {x v : V} {X : Finset V}

theorem disjoint : Disjoint (peaks G x) (loss G x) :=
  disjoint_left.mpr fun _ hv hu => by
    have := (mem_filter.mp hv).2.1
    have := (mem_filter.mp hu).2.1
    omega

theorem counts : (peaks G x).card + (loss G x).card ≤ (Z G x).card := by
  rw [← card_union_of_disjoint disjoint]
  exact card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))

theorem four_miss (h4 : G.CliqueFree 4) (size : X.card = 4) :
    ∃ u ∈ X, ∃ v ∈ X, u ≠ v ∧ ¬ G.Adj u v := by
  by_contra! bad
  exact h4 X ⟨fun _ hu _ hv n => bad _ hu _ hv n,size⟩

variable (info : SmallInfo G x)
include info

theorem no_four (hp : 4 ≤ (peaks G x).card) (hl : (loss G x).card = 4) : False := by
  have cross (u) (hu : u ∈ peaks G x) (v) (hv : v ∈ loss G x) : ¬ G.Adj u v := by
    have eq := eq_of_subset_of_card_le (inter_subset_right (s₁:=link G x u) (s₂:=loss G x))
      (hl.le.trans (info.four_loss hu))
    exact (small_mem.mp (mem_inter.mp (show v ∈ link G x u ∩ loss G x from eq.symm ▸ hv)).1).2.2
  obtain ⟨Y,sub,ys⟩ := exists_subset_card_eq hp
  obtain ⟨u,hu,v,hv,uv,no⟩ := four_miss info.h4 ys
  obtain ⟨i,hi,j,hj,ij,none⟩ := four_miss info.h4 hl
  let A : Finset V := {u,v}
  let B : Finset V := {i,j}
  have pa : A ⊆ peaks G x := insert_subset (sub hu) (singleton_subset_iff.mpr (sub hv))
  have pb : B ⊆ loss G x := insert_subset hi (singleton_subset_iff.mpr hj)
  have sa : A ⊆ Z G x := pa.trans (filter_subset _ _)
  have sb : B ⊆ Z G x := pb.trans (filter_subset _ _)
  have ind : G.IsIndepSet (↑(A ∪ B) : Set V) := by
    intro a ha b hb ne adj
    rcases mem_union.mp ha with p|q <;> rcases mem_union.mp hb with r|s
    · exact Small.pair_independent no p r ne adj
    · exact cross a (pa p) b (pb s) adj
    · exact cross b (pa r) a (pb q) adj.symm
    · exact Small.pair_independent none q s ne adj
  have sz : r G x ≤ (A ∪ B).card := by
    rw [card_union_of_disjoint ((disjoint.mono_left pa).mono_right pb)]
    simp [A,B,uv,ij,r,info.d]
  obtain ⟨_,_,_,a,_,b,e,_⟩ := support_Z info.pure info.cap (union_subset sa sb) sz
    (fun _ p _ q _ _ z => ind p q z.1.ne z.1) (fun _ p _ q z => ind p q z.1.ne z.1)
  exact ind a b e.ne e

theorem no_five (size : (Z G x).card = 10)
    (hp : (peaks G x).card = 5) (hl : (loss G x).card = 5) (wgt : 40 ≤ W G x) :
    False := by
  have all : peaks G x ∪ loss G x = Z G x := by
    apply eq_of_subset_of_card_le (union_subset (filter_subset _ _) (filter_subset _ _))
    change (Z G x).card ≤ (peaks G x ∪ loss G x).card
    rw [card_union_of_disjoint disjoint,hp,hl,size]
  have hi : (∑ u ∈ Z G x, h G x u) ≤ 55 := by
    rw [← all,sum_union disjoint]
    have a := sum_le_sum (s:=peaks G x) (f:=h G x) (g:=fun _ => 6)
      (fun u hu => info.bound u (mem_filter.mp hu).1)
    have b := sum_le_sum (s:=loss G x) (f:=h G x) (g:=fun _ => 5)
      (fun u hu => (mem_filter.mp hu).2.1)
    simpa [hp,hl] using Nat.add_le_add a b
  have lo : 15 ≤ ∑ u ∈ Z G x, a G x u := by
    rw [← all,sum_union disjoint]
    have a' := sum_le_sum (s:=peaks G x) (f:=fun _ => 1) (g:=a G x)
      (fun u hu => info.positive u (mem_filter.mp hu).1)
    have b := sum_le_sum (s:=loss G x) (f:=fun _ => 2) (g:=a G x)
      (fun u hu => (mem_filter.mp hu).2.2)
    simpa [hp,hl] using Nat.add_le_add a' b
  obtain ⟨k,even⟩ := arcs_even Gᶜ (Z G x)
  have eq : (∑ u ∈ Z G x, h G x u) = 2*k := by
    simp only [h,link_as_nb]
    exact even
  unfold W w at wgt
  rw [sum_sub_distrib,← Nat.cast_sum,← Nat.cast_sum] at wgt
  omega

end Erdos151.Order67.G11.PureAnchor.Ten.SmallInfo
