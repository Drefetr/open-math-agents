import Order67G11TenRootClip
import Order67G11PureTwelve

/-! The only possible failure of the clipped bound at a pure degree-twelve
root has exactly two zero-contact outsiders, total private deficit two
and at least ten full private pairs. All these outsiders are low. -/
namespace Erdos151.Order67.G11.PureAnchor.TwelveClip
open Finset SimpleGraph G12
open scoped Classical

variable {G : SimpleGraph (Fin 67)} {x y z p : Fin 67}

structure Short (G : SimpleGraph (Fin 67)) (x : Fin 67) : Prop where
  h4 : G.CliqueFree 4
  cap : ∀ T, Safe G T → T.card ≤ 13
  spare : Spare G
  pure : G.degree x = bareDegree G x
  d : G.degree x = 12
  cheap : (∑ z ∈ outsiderSet G x, contactLambda2 G x z) + clipSlack G x < 166

namespace Short
variable (H : Short G x)
include H

theorem stats :
    (Z G x).card = 2 ∧ (∑ y ∈ S G x, m G x y) = 2 ∧ 10 ≤ (full G x).card := by
  have floor := twelve_defect H.h4 H.cap H.spare H.pure H.d
  have num : (outsiderSet G x).card = 54 := by
    have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
      ext z
      simp [outsiderSet]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,H.d]
  have total : (∑ y ∈ S G x, m G x y) + (∑ y ∈ S G x, (P G x y).card) = 24 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ S G x, r G x :=
        sum_congr rfl fun _ hy => Nat.sub_add_cancel (card_P H.pure H.cap hy)
      _ = 24 := by rw [sum_const,smul_eq_mul,card_S,r,H.d]
  have := lambda_lower G x
  have := H.cheap
  have := full_plus_defect G x
  have := H.d
  have := card_Z_twelve H.h4 H.pure H.cap H.d
  by_cases three : (Z G x).card = 3
  · have := twelve_three H.h4 H.pure H.cap H.d three
    omega
  have pos := twelve_positive H.h4 H.cap H.spare H.pure H.d
    (card_pos.mp (by omega))
  omega

theorem anchors (hz : z ∈ Z G x) : (A G x z).Nonempty :=
  A_nonempty H.spare H.pure H.cap (by have := H.d; omega)
    (by have := H.stats; omega) hz

theorem union_bound {v : Fin 67} (hz : z ∈ Z G x) (hv : v ∈ Z G x) :
    (A G x z ∪ A G x v).card ≤ 2 := by
  let B := A G x z ∪ A G x v
  have sub : B ⊆ S G x := union_subset (filter_subset _ _) (filter_subset _ _)
  have pay (a) (ha : a ∈ B) : 1 ≤ m G x a := by
    rcases mem_union.mp ha with l|r
    · exact defect_of_member (a := z) H.h4 H.pure H.cap (sub ha)
        (mem_filter.mpr ⟨hz,(mem_filter.mp l).2⟩)
    · exact defect_of_member (a := v) H.h4 H.pure H.cap (sub ha)
        (mem_filter.mpr ⟨hv,(mem_filter.mp r).2⟩)
  have count : B.card ≤ ∑ a ∈ B, m G x a := by simpa using sum_le_sum pay
  exact (count.trans (sum_le_sum_of_subset sub)).trans_eq H.stats.2.1

theorem low (hz : z ∈ outsiderSet G x) (q : contactB G x z ≤ 1) :
    bareDegree G z ≤ 5 := by
  by_contra! hi
  have h : z ∈ outsiderSet G x ∩ highSet G :=
    mem_inter.mpr ⟨hz,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have slack : 4-contactLambda2 G x z ≤ clipSlack G x :=
    single_le_sum (f:=fun u => 4-contactLambda2 G x u) (fun _ _ => Nat.zero_le _) h
  rw [Ten.pure_cost H.pure] at slack
  have := twelve_floor H.h4 H.cap H.spare H.pure H.d
  have := H.cheap
  omega

theorem low_Z (hz : z ∈ Z G x) : bareDegree G z ≤ 5 := by
  apply H.low (mem_filter.mp hz).1
  have eq : contactB G x z = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_of_forall_notMem
    intro y hy
    obtain ⟨sy,e⟩ := mem_filter.mp hy
    exact zero_contact sy hz ⟨e.1.symm,fun ⟨w,u,v⟩ => e.2 ⟨w,v,u⟩⟩
  omega

theorem low_P (hp : p ∈ P G x y) : bareDegree G p ≤ 5 := by
  apply H.low (mem_filter.mp hp).1
  refine le_trans (card_le_card (t:={y}) ?_) (card_singleton y).le
  intro a ha
  obtain ⟨sa,e⟩ := mem_filter.mp ha
  exact mem_singleton.mpr ((mem_filter.mp hp).2.2 a sa ⟨e.1.symm,fun ⟨w,u,v⟩ => e.2 ⟨w,v,u⟩⟩)

theorem degree (z) : G.degree z ≤ 13 := by
  simpa using H.cap _ (Erdos151.Pack_Clique151Pivot_good_neighborhood G H.h4 z)

#print axioms stats
#print axioms low_P
end Short
end Erdos151.Order67.G11.PureAnchor.TwelveClip
