import Order67G11TenRootClip

/-! At equality in the clipped charge, private vertices and vertices
with no bare contact are low. Every bare edge from a zero to a high
vertex must therefore be paid in addition to the usual demands. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z : Fin 67}

private theorem strict_capacity (hz : z ∈ Z G x)
    (low : ∀ u ∈ Z G x, u ∉ highSet G)
    (priv : ∀ y ∈ S G x, ∀ u ∈ P G x y, u ∉ highSet G) :
    rZ G x z + (A G x z).card + (∑ y ∈ S G x, hits G x y z) + highBareContacts G z ≤ G.degree z := by
  let F := fun y => (P G x y).filter (G.Adj z)
  let U := (Z G x).filter (G.Adj z)
  have dis : Disjoint U (A G x z) :=
    (disjoint_Z G x).symm.mono (filter_subset _ _) (filter_subset _ _)
  have dis' : Disjoint (U ∪ A G x z) ((S G x).biUnion F) := by
    refine Finset.disjoint_left.mpr ?_
    intro p hp h
    obtain ⟨y,hy,f⟩ := mem_biUnion.mp h
    have py := (mem_filter.mp f).1
    rcases mem_union.mp hp with u|a
    · exact Finset.disjoint_left.mp (P_disjoint_Z hy) py (mem_filter.mp u).1
    exact Finset.disjoint_left.mp (disjoint_P G x y) (mem_filter.mp a).1 py
  have sub : U ∪ A G x z ∪ ((S G x).biUnion F) ⊆ G.neighborFinset z := by
    intro p hp
    apply (G.mem_neighborFinset _ _).mpr
    rcases mem_union.mp hp with u|f
    · rcases mem_union.mp u with z'|a
      · exact (mem_filter.mp z').2
      exact (mem_filter.mp a).2.symm
    obtain ⟨y,_,h⟩ := mem_biUnion.mp f
    exact (mem_filter.mp h).2
  let H := (highSet G).filter (Bare G z)
  have sep : Disjoint (U ∪ A G x z ∪ ((S G x).biUnion F)) H := by
    apply Finset.disjoint_left.mpr
    intro p hp hu
    obtain ⟨hi,b⟩ := mem_filter.mp hu
    rcases mem_union.mp hp with k|f
    · rcases mem_union.mp k with a|a
      · exact low _ (mem_filter.mp a).1 hi
      · exact zero_contact (mem_filter.mp a).1 hz (low_bare_flip G b)
    obtain ⟨y,hy,py⟩ := mem_biUnion.mp f
    exact priv y hy p (mem_filter.mp py).1 hi
  have bound := card_le_card (union_subset sub
    (show H ⊆ G.neighborFinset z from fun _ h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp h).2.1))
  rw [card_union_of_disjoint sep,card_union_of_disjoint dis',card_union_of_disjoint dis,
    card_biUnion (fun y hy a _ ne => (P_disjoint hy ne).mono (filter_subset _ _) (filter_subset _ _)),
    card_neighborFinset_eq_degree] at bound
  exact bound

namespace Tight
variable (C : Tight G x 10)
include C

theorem weight_limit (lo : 13 ≤ (Z G x).card) :
    W G x ≤ 6*((Z G x).card : Int) - 5 ∧ ((Z G x).card = 13 → W G x ≤ 67) := by
  let P := (Z G x).filter fun u => 7 ≤ h G x u ∧ a G x u = 1
  have small : P.card ≤ 3 := by
    apply C.clique_bound
    intro i ii j jj ne
    obtain ⟨zi,bi,_⟩ := mem_filter.mp ii
    obtain ⟨zj,_,on⟩ := mem_filter.mp jj
    by_contra no
    have := (C.high zi bi).2.1 _ (mem_link.mpr ⟨ne.symm,zj,no⟩)
    omega
  by_cases ex : P.Nonempty
  · obtain ⟨z,hz⟩ := ex
    obtain ⟨s,big,one⟩ := mem_filter.mp hz
    have each (u) (hu : u ∈ Z G x) :
        w G x u + (if u ∈ link G x z then 2 else 0) ≤
          6 + (if u ∈ P then 1 else 0) := by
      have := C.bound hu
      have := C.positive u hu
      by_cases mem : u ∈ link G x z
      · have := (C.high s big).2.1 u mem
        have low : h G x u ≤ 6 := by
          by_contra! bad
          have := (C.high hu bad).2.1 z (reverse_link s mem)
          omega
        unfold w
        split_ifs <;> omega
      simp only [if_neg mem]
      simp only [P,mem_filter,hu,true_and,w]
      split <;> omega
    have cut {U : Finset (Fin 67)} (sub : U ⊆ Z G x) : (Z G x).filter (· ∈ U) = U := by
      ext u
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
    have sum := sum_le_sum each
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,cut (link_subset _ _ _),
      cut (show P ⊆ Z G x from filter_subset _ _),sum_const,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
    change W G x + (h G x z : Int)*2 ≤ ((Z G x).card : Int)*6 + (P.card : Int)*1 at sum
    constructor <;> omega
  have rate (u) (hu : u ∈ Z G x) : w G x u ≤ 6 ∧ (w G x u = 6 → h G x u = 8) := by
    have := C.positive u hu
    have := C.bound hu
    have no : ¬(7 ≤ h G x u ∧ a G x u = 1) := fun p => ex ⟨u,mem_filter.mpr ⟨hu,p⟩⟩
    unfold w
    omega
  by_cases peak : ∃ z ∈ Z G x, w G x z = 6
  · obtain ⟨z,hz,six⟩ := peak
    have high := (rate z hz).2 six
    have big := (C.high hz (by omega)).2.2 high
    have cost := sum_le_sum (s:=link G x z) fun u hu =>
      show (a G x u : Int) ≤ 2 + (6-w G x u) by
        have := C.bound (link_subset G x z hu)
        unfold w
        omega
    rw [← Nat.cast_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at cost
    have total := sum_le_sum_of_subset_of_nonneg (link_subset G x z)
      (f:=fun u => 6 - w G x u) (fun u hu _ => sub_nonneg.mpr (rate u hu).1)
    rw [sum_sub_distrib (s := Z G x),sum_const,nsmul_eq_mul] at total
    have z8 := (C.high hz (by omega)).1
    constructor
    · unfold W
      unfold h at high
      omega
    · omega
  push Not at peak
  have hi := sum_le_sum (s:=Z G x) fun u hu => show w G x u ≤ 5 by
    have := rate u hu
    have := peak u hu
    omega
  rw [sum_const,nsmul_eq_mul] at hi
  unfold W
  constructor <;> omega

theorem shortfall (lo : 13 ≤ (Z G x).card)
    (low : ∀ u ∈ Z G x, u ∉ highSet G)
    (priv : ∀ y ∈ S G x, ∀ u ∈ P G x y, u ∉ highSet G) :
    29 ≤ ∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z) := by
  let f := fun z => G.degree z - 10 - highBareContacts G z
  have count (z) (hz : z ∈ Z G x) :
      ((∑ y ∈ S G x, hits G x y z : Nat) : Int) ≤ 11 - ((Z G x).card : Int) + w G x z + (f z : Int) := by
    have := strict_capacity hz low priv
    have := split_degree hz
    unfold f w a
    omega
  have total : (paid G x : Int) ≤ (Z G x).card * (11 - ((Z G x).card : Int)) + W G x +
      (∑ z ∈ Z G x, f z : Nat) := by
    unfold paid spent W
    rw [sum_comm,Nat.cast_sum,Nat.cast_sum]
    have b := sum_le_sum count
    rw [sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at b
    exact b
  have top : (Z G x).card ≤ 17 := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Z G x).card by omega)
    have := C.min_h hz
    have := C.bound hz
    omega
  have dem := C.demand (by omega)
  have loss := C.loss
  have upper := C.weight_limit lo
  have sub : Z G x ⊆ univ.filter (fun v => bareDegree G v < 6) := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge (fun h => low z hz (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f := f) (by intros; omega))
  generalize (∑ z ∈ Z G x, f z) = V at total ⊢
  rcases (show (Z G x).card = 13 ∨ (Z G x).card = 14 ∨ (Z G x).card = 15 ∨ (Z G x).card = 16 ∨ (Z G x).card = 17 by omega)
    with h|h|h|h|h <;> rw [h] at total dem <;> norm_num at total dem <;> omega

end Tight

end Erdos151.Order67.G11.PureAnchor.Ten
