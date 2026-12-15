import Order67G11TenRootLittle
import Order67G11TenRootRamsey

/-! At most three vertices with a single anchor have complementary
degree at least seven. Each one imposes a simultaneous loss on its link. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open Finset SimpleGraph Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z : Fin 67}

theorem reverse_link (hz : z ∈ Z G x) (hu : u ∈ link G x z) : z ∈ link G x u :=
  mem_link.mpr ⟨(mem_link.mp hu).1.symm,hz,fun e => (mem_link.mp hu).2.2 e.symm⟩

namespace Tight
variable {gap : Nat} (C : Tight G x gap)
include C

theorem demand (lo : 13 ≤ (Z G x).card) :
    10*(3*((Z G x).card-3)) ≤ 2*paid G x + ((Z G x).card-3)*(∑ y ∈ S G x, m G x y) := by
  let n := (Z G x).card
  have e := C.rates8.pay rfl Subset.rfl (a:=3*(n-3)) (b:=2) (c:=n-3)
    (fun j p rate => by
      change Rate n 8 j p at rate
      change 13 ≤ n at lo
      unfold Rate at rate
      by_cases j3 : 3 ≤ j
      · have le := Nat.mul_le_mul_left (n-3) j3
        rw [mul_comm _ 3] at le
        omega
      interval_cases j <;> omega)
  rw [card_S,C.d] at e
  exact e

theorem band (g : 11 ≤ gap) (lo : 13 ≤ (Z G x).card) :
    (Z G x).card ≤ 17 ∧
    ((Z G x).card = 13 → 62 ≤ W G x) ∧
    ((Z G x).card = 14 → 72 ≤ W G x) ∧
    ((Z G x).card = 15 → 81 ≤ W G x) ∧
    ((Z G x).card = 16 → 91 ≤ W G x) ∧
    ((Z G x).card = 17 → 100 ≤ W G x) := by
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < (Z G x).card by omega)
  have := C.bound hz
  have := C.min_h hz
  have l := C.loss
  have t := C.total
  have q := C.demand lo
  refine ⟨by omega,?_,?_,?_,?_,?_⟩ <;> intro e <;> rw [e] at t q <;> norm_num at t q <;> omega

theorem apex (lo : 13 ≤ (Z G x).card) (g : 11 ≤ gap)
    (hz : z ∈ Z G x) (hi : 7 ≤ h G x z) (one : a G x z = 1) : False := by
  let P := (Z G x).filter fun u => 7 ≤ h G x u ∧ a G x u = 1
  have small : P.card ≤ 3 := by
    apply C.clique_bound
    intro i ii j jj ne
    obtain ⟨zi,bi,_⟩ := mem_filter.mp ii
    obtain ⟨zj,_,on⟩ := mem_filter.mp jj
    by_contra no
    have := (C.high zi bi).2.1 _ (mem_link.mpr ⟨ne.symm,zj,no⟩)
    omega
  obtain ⟨top,t13,t14,t15,t16,t17⟩ := C.band g lo
  let b : Int := if (Z G x).card ≤ 14 then 5 else 6
  have rate (i) (ii : i ∈ Z G x) :
      w G x i + (if i ∈ link G x z then b-4 else 0) ≤
      b + (if i ∈ P then (if (Z G x).card = 14 then 2 else 1) else 0) := by
    have pos := C.positive i ii
    have up := C.bound ii
    have key : 7 ≤ h G x i → h G x i + a G x i ≤ (Z G x).card - 5 := by
      intro big
      have q := (C.high ii big).1
      unfold w at q
      omega
    unfold w
    by_cases li : i ∈ link G x z
    · have a2 := (C.high hz hi).2.1 i li
      have deg : h G x i ≤ 6 := by
        by_contra! big
        have := (C.high ii big).2.1 z (reverse_link hz li)
        omega
      rw [if_pos li]
      split_ifs <;> omega
    rw [if_neg li]
    unfold b
    by_cases big : 7 ≤ h G x i
    · specialize key big
      by_cases oo : a G x i = 1
      · rw [if_pos (show i ∈ P from mem_filter.mpr ⟨ii,big,oo⟩)]
        split_ifs <;> omega
      split_ifs <;> omega
    split_ifs <;> omega
  have s := sum_le_sum rate
  have cut {U : Finset (Fin 67)} (sub : U ⊆ Z G x) : (Z G x).filter (· ∈ U) = U := by
    ext i
    simp only [mem_filter]
    exact ⟨And.right, fun h => ⟨sub h,h⟩⟩
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter,cut (link_subset _ _ _),
    cut (show P ⊆ Z G x from filter_subset _ _),sum_const,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul,nsmul_eq_mul] at s
  change W G x + (h G x z : Int)*(b-4) ≤ ((Z G x).card : Int)*b + _ at s
  unfold b at s
  split_ifs at s <;> norm_num at s <;> omega

theorem regular (lo : 13 ≤ (Z G x).card) (g : 11 ≤ gap)
    (z) (hz : z ∈ Z G x) : w G x z ≤ 6 ∧ (w G x z = 6 → h G x z = 8) := by
  have := C.bound hz
  have := C.positive z hz
  have ne : h G x z ≤ 6 ∨ a G x z ≠ 1 :=
    or_iff_not_imp_left.mpr fun hi => C.apex lo g hz (by omega)
  unfold w
  omega

theorem large (lo : 13 ≤ (Z G x).card) (g : 11 ≤ gap) : 15 ≤ (Z G x).card := by
  obtain ⟨_,t13,t14,_⟩ := C.band g lo
  by_contra! bad
  have cond (z) (hz : z ∈ Z G x) (big : 7 ≤ h G x z) : h G x z + a G x z ≤ 9 ∧ 2 ≤ a G x z := by
    have q := (C.high hz big).1
    have := C.positive z hz
    have ne : a G x z ≠ 1 := C.apex lo g hz big
    unfold w at q
    omega
  by_cases e : (Z G x).card = 13
  · have six (z) (hz : z ∈ Z G x) : h G x z ≤ 6 := by
      by_contra! big
      have q := (C.high hz big).1
      have := cond z hz big
      unfold w at q
      omega
    have := coarse_weight C.positive six C.many
    omega
  have each (z) (hz : z ∈ Z G x) : w G x z ≤ 5 := by
    have := C.positive z hz
    have := cond z hz
    unfold w
    omega
  have t := sum_le_sum each
  rw [sum_const,nsmul_eq_mul] at t
  unfold W at t14
  omega

end Tight
end Erdos151.Order67.G11.PureAnchor.Ten
