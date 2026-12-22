import Order67G11TenWeight66

/-! The common neighbourhood bound rules out a triangle of
complementary degree-eight vertices when there are fourteen zeros. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z i j : Fin 67}

theorem Root.fourteen_peak (R : Root G x) (n : (Z G x).card = 14)
    (hz : z ∈ Z G x) (eight : h G x z = 8) :
    ((link G x z).filter (fun u => h G x u = 8)).card ≤ 3 := by
  apply R.clique_bound
  intro i hi j hj ne
  by_contra no
  obtain ⟨iz,ii⟩ := mem_filter.mp hi
  obtain ⟨jz,jj⟩ := mem_filter.mp hj
  have a := R.common_three hz iz
  have b := R.common_three hz jz
  have c := R.common_three (link_subset _ _ _ iz)
    (mem_link.mpr ⟨ne.symm,link_subset _ _ _ jz,no⟩)
  have top := card_le_card (union_subset (link_subset G x z)
      (union_subset (link_subset G x i) (link_subset G x j)))
  have add := card_union_add_card_inter (link G x z) (link G x i ∪ link G x j)
  have rest := card_union_add_card_inter (link G x i) (link G x j)
  rw [inter_union_distrib_left] at add
  have := card_union_le (link G x z ∩ link G x i) (link G x z ∩ link G x j)
  unfold h at eight ii jj
  omega

private theorem plate_capacity (hz : z ∈ Z G x)
    (D : Finset (Fin 67)) (low : ∀ u ∈ Z G x, u ∈ highSet G → u ∈ D)
    (priv : ∀ y ∈ S G x, ∀ u ∈ P G x y, u ∈ highSet G → u ∈ D) :
    rZ G x z + (A G x z).card + (∑ y ∈ S G x, hits G x y z) + highBareContacts G z ≤ G.degree z + (D.filter (Bare G z)).card := by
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
  have sep : Disjoint (U ∪ A G x z ∪ ((S G x).biUnion F)) (H \ D) := by
    apply Finset.disjoint_left.mpr
    intro p hp hu
    obtain ⟨hh,no⟩ := mem_sdiff.mp hu
    obtain ⟨hi,b⟩ := mem_filter.mp hh
    rcases mem_union.mp hp with k|f
    · rcases mem_union.mp k with a|a
      · exact no (low _ (mem_filter.mp a).1 hi)
      · exact zero_contact (mem_filter.mp a).1 hz (low_bare_flip G b)
    obtain ⟨y,hy,py⟩ := mem_biUnion.mp f
    exact no (priv y hy p (mem_filter.mp py).1 hi)
  have bound := card_le_card (union_subset sub
    (show H \ D ⊆ G.neighborFinset z from fun _ h => (G.mem_neighborFinset _ _).mpr (mem_filter.mp (mem_sdiff.mp h).1).2.1))
  rw [card_union_of_disjoint sep,card_union_of_disjoint dis',card_union_of_disjoint dis,
    card_biUnion (fun y hy a _ ne => (P_disjoint hy ne).mono (filter_subset _ _) (filter_subset _ _)),
    card_neighborFinset_eq_degree] at bound
  have card : H.card ≤ (H \ D).card + (D.filter (Bare G z)).card := by
    apply le_trans _ (card_union_le _ _)
    apply card_le_card
    intro p hp
    by_cases hd : p ∈ D
    · exact mem_union_right _ (mem_filter.mpr ⟨hd,(mem_filter.mp hp).2⟩)
    exact mem_union_left _ (mem_sdiff.mpr ⟨hp,hd⟩)
  change U.card + (A G x z).card + (∑ y ∈ S G x, (F y).card) + H.card ≤ _
  unfold F
  omega

namespace Tight
variable {gap : Nat} (C : Tight G x gap)
include C

theorem fourteen_weight (n : (Z G x).card = 14) : W G x ≤ 74 := by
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
    omega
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
    have count := C.fourteen_peak n hz high
    have cost := sum_le_sum (s:=link G x z) fun u hu =>
      show (a G x u : Int) ≤ 1 + (6 - w G x u) + (if h G x u = 8 then 1 else 0) by
        have := C.bound (link_subset G x z hu)
        unfold w
        split <;> omega
    rw [← Nat.cast_sum,sum_add_distrib,sum_add_distrib,← sum_filter,sum_const,
      sum_const,nsmul_eq_mul,nsmul_eq_mul] at cost
    have total := sum_le_sum_of_subset_of_nonneg (link_subset G x z)
      (f:=fun u => 6 - w G x u) (fun u hu _ => sub_nonneg.mpr (rate u hu).1)
    rw [sum_sub_distrib (s := Z G x),sum_const,nsmul_eq_mul] at total
    unfold W
    unfold h at high
    omega
  push Not at peak
  have hi := sum_le_sum (s:=Z G x) fun u hu => show w G x u ≤ 5 by
    have := rate u hu
    have := peak u hu
    omega
  rw [sum_const,nsmul_eq_mul] at hi
  unfold W
  omega

theorem demand_full13 (n : (Z G x).card = 13) (some : 1 ≤ (full G x).card) :
    153 ≤ paid G x + 5*(∑ y ∈ S G x, m G x y) := by
  have cost (y) (hy : y ∈ S G x) :
      15 + (if m G x y = 0 then 3 else 0) ≤ spent G x y + 5*m G x y := by
    have r := C.rates8 y hy
    unfold Rate at r
    rw [n] at r
    split <;> omega
  have bound := sum_le_sum cost
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_S,C.d,← sum_filter,sum_const,
    smul_eq_mul,sum_add_distrib,← mul_sum] at bound
  unfold paid
  unfold full at some
  omega

theorem plate_more {g : Nat} (choose : g = 8 ∨ g = 9) (lo : 13 ≤ (Z G x).card)
    (extra : (Z G x).card = 13 → g = 8 ∧ 1 ≤ (full G x).card)
    (D : Finset (Fin 67)) (low : ∀ u ∈ Z G x, u ∈ highSet G → u ∈ D)
    (priv : ∀ y ∈ S G x, ∀ u ∈ P G x y, u ∈ highSet G → u ∈ D)
    (few : D.card + (Z G x ∩ highSet G).card + g ≤ gap) (_strong : gap ≤ 10) :
    (if g = 8 then 23 else 29) ≤ ∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z) := by
  let f := fun z => G.degree z - 10 - highBareContacts G z
  have count (z) (hz : z ∈ Z G x) :
      ((∑ y ∈ S G x, hits G x y z : Nat) : Int) ≤ 11 - ((Z G x).card : Int) + w G x z + (f z : Int) + ((D.filter (Bare G z)).card : Int) := by
    have := plate_capacity hz D low priv
    have := split_degree hz
    unfold f w a
    omega
  have debit : ∑ z ∈ Z G x, (D.filter (Bare G z)).card ≤ D.card * 3 := by
    calc
      _ = ∑ p ∈ D, ((Z G x).filter (Bare G p)).card := by
        simp only [card_filter]
        rw [sum_comm]
        refine sum_congr rfl (fun p _ => sum_congr rfl (fun z _ => ?_))
        rw [show Bare G z p ↔ Bare G p z from ⟨low_bare_flip G,low_bare_flip G⟩]
      _ ≤ ∑ _p ∈ D, 3 := by
        apply sum_le_sum
        intro p _
        let T := (Z G x).filter (Bare G p)
        have ind : G.IsIndepSet T := fun i hi j hj _ e =>
          (mem_filter.mp hi).2.2 ⟨j,(mem_filter.mp hj).2.1.symm,e.symm⟩
        have sub : T ⊆ Z G x := filter_subset _ _
        have lim := C.cap _ (safe_union_of_independent (independent C.pure) ind
          (fun _ ha _ ht => zero_contact ha (sub ht)))
        rw [card_union_of_disjoint ((disjoint_Z G x).mono_right sub),card_S,C.d] at lim
        change T.card ≤ 3
        omega
      _ = _ := by simp
  have total : (paid G x : Int) ≤ (Z G x).card * (11 - ((Z G x).card : Int)) + W G x +
      (∑ z ∈ Z G x, f z : Nat) + (∑ z ∈ Z G x, (D.filter (Bare G z)).card : Nat) := by
    unfold paid spent W
    rw [sum_comm,Nat.cast_sum,Nat.cast_sum,Nat.cast_sum]
    have b := sum_le_sum count
    rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_const,nsmul_eq_mul] at b
    exact b
  have top : (Z G x).card ≤ 17 := by
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Z G x).card by omega)
    have := C.min_h hz
    have := C.bound hz
    omega
  have loss := C.loss
  have sub : Z G x \ highSet G ⊆ univ.filter (fun v => bareDegree G v < 6) := by
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,Nat.lt_of_not_ge (fun h => (mem_sdiff.mp hz).2 (mem_filter.mpr ⟨mem_univ _,h⟩))⟩
  have high (u) (_ : u ∈ Z G x ∩ highSet G) : f u ≤ 3 := by
    have hd : G.degree u ≤ 13 := by simpa using C.cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G C.h4 u)
    unfold f
    omega
  have lim := sum_le_sum high
  rw [sum_const,smul_eq_mul] at lim
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (f := f) (by intros; omega))
  have diff : Z G x \ (Z G x ∩ highSet G) = Z G x \ highSet G := by ext; simp
  rw [← sum_sdiff (show Z G x ∩ highSet G ⊆ Z G x from inter_subset_left) (f := f),diff] at total
  generalize (∑ z ∈ Z G x \ highSet G, f z) = V at total ⊢
  generalize (∑ z ∈ Z G x, (D.filter (Bare G z)).card) = L at debit total
  generalize (∑ z ∈ Z G x ∩ highSet G, f z) = O at lim total
  have dem := C.demand (by omega)
  have upper := TightWeight66.weight_extra C (by omega)
  have fourteen : (Z G x).card = 14 → W G x ≤ 74 := C.fourteen_weight
  by_cases z13 : (Z G x).card = 13
  · obtain ⟨rfl,one⟩ := extra z13
    have lim13 := upper.2 z13
    have pay := C.demand_full13 z13 one
    rw [z13] at total
    norm_num at total ⊢
    omega
  rcases (show (Z G x).card = 14 ∨ (Z G x).card = 15 ∨ (Z G x).card = 16 ∨ (Z G x).card = 17 by omega)
    with h|h|h|h <;> rw [h] at total dem <;> norm_num at total dem <;> split <;> omega

theorem plate {g : Nat} (choose : g = 8 ∨ g = 9) (lo : 14 ≤ (Z G x).card)
    (D : Finset (Fin 67)) (low : ∀ u ∈ Z G x, u ∈ highSet G → u ∈ D)
    (priv : ∀ y ∈ S G x, ∀ u ∈ P G x y, u ∈ highSet G → u ∈ D)
    (few : D.card + (Z G x ∩ highSet G).card + g ≤ gap) (_strong : gap ≤ 10) :
    (if g = 8 then 23 else 29) ≤ ∑ z ∈ univ.filter (fun v => bareDegree G v < 6), (G.degree z - 10 - highBareContacts G z) :=
  C.plate_more choose (by omega) (by omega) D low priv few _strong

end Tight
end Erdos151.Order67.G11.PureAnchor.Ten
