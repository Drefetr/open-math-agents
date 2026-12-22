import Order67G11TenRootThirteen

/-! The sharp degree-thirteen weight bound for the Ten certificate. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z : Fin 67}

namespace TightWeight66
variable {gap : Nat} (C : Tight G x gap)
include C

theorem weight_extra (lo : 13 ≤ (Z G x).card) :
    W G x ≤ 6*((Z G x).card : Int) - 5 ∧ ((Z G x).card = 13 → W G x ≤ 66) := by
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
    let E := P.filter fun u => h G x u = 8
    have apex : ∃ v ∈ P, E.card ≤ 2*h G x v - 12 := by
      rcases E.eq_empty_or_nonempty with e|⟨v,hv⟩
      · exact ⟨z,mem_filter.mpr ⟨s,big,one⟩,by rw [e]; simp⟩
      obtain ⟨vp,ht⟩ := mem_filter.mp hv
      have := card_le_card (show E ⊆ P from filter_subset _ _)
      exact ⟨v,vp,by omega⟩
    obtain ⟨v,vp,top⟩ := apex
    obtain ⟨vs,vb,_⟩ := mem_filter.mp vp
    have each (u) (hu : u ∈ Z G x) :
        w G x u + (if u ∈ link G x v then 2 else 0) ≤
          6 + (if u ∈ E then 1 else 0) := by
      have := C.bound hu
      have := C.positive u hu
      by_cases mem : u ∈ link G x v
      · have := (C.high vs vb).2.1 u mem
        have low : h G x u ≤ 6 := by
          by_contra! bad
          have := (C.high hu bad).2.1 v (reverse_link vs mem)
          omega
        unfold w
        split_ifs <;> omega
      simp only [if_neg mem]
      simp only [E,P,mem_filter,hu,true_and,w]
      split <;> omega
    have cut {U : Finset (Fin 67)} (sub : U ⊆ Z G x) : (Z G x).filter (· ∈ U) = U := by
      ext u
      exact ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨sub h,h⟩⟩
    have sum := sum_le_sum each
    rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,cut (link_subset _ _ _),
      cut (show E ⊆ Z G x from (filter_subset _ _).trans (filter_subset _ _)),sum_const,sum_const,sum_const,
      nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
    change W G x + (h G x v : Int)*2 ≤ ((Z G x).card : Int)*6 + (E.card : Int)*1 at sum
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
    constructor
    · have cost := sum_le_sum (s:=link G x z) fun u hu =>
        show (a G x u : Int) ≤ 2 + (6-w G x u) by
          have := C.bound (link_subset G x z hu)
          unfold w
          omega
      rw [← Nat.cast_sum,sum_add_distrib,sum_const,nsmul_eq_mul] at cost
      have total := sum_le_sum_of_subset_of_nonneg (link_subset G x z)
        (f:=fun u => 6 - w G x u) (fun u hu _ => sub_nonneg.mpr (rate u hu).1)
      rw [sum_sub_distrib (s := Z G x),sum_const,nsmul_eq_mul] at total
      have z8 := (C.high hz (by omega)).1
      unfold W
      unfold h at high
      omega
    · intro n
      have many := C.total_eight n hz high
      have each (u) (hu : u ∈ Z G x) :
          w G x u + (if u ∈ link G x z then (a G x u : Int) - 2 else 0) ≤
            5 + (if h G x u = 8 then 1 else 0) := by
        have := rate u hu
        have := C.bound hu
        by_cases inside : u ∈ link G x z
        · unfold w
          split_ifs <;> omega
        simp only [if_neg inside]
        split <;> omega
      have eq : (Z G x).filter (· ∈ link G x z) = link G x z := by
        ext i
        exact ⟨fun e => (mem_filter.mp e).2,fun e => mem_filter.mpr ⟨link_subset _ _ _ e,e⟩⟩
      have sum := sum_le_sum each
      rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,eq,
        sum_sub_distrib,← Nat.cast_sum,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at sum
      unfold h at high
      unfold W
      omega
  push Not at peak
  have hi := sum_le_sum (s:=Z G x) fun u hu => show w G x u ≤ 5 by
    have := rate u hu
    have := peak u hu
    omega
  rw [sum_const,nsmul_eq_mul] at hi
  unfold W
  constructor <;> omega

end TightWeight66
end Erdos151.Order67.G11.PureAnchor.Ten
