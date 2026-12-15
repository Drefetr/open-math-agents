import Order67G11ElevenRootSmallReserve
import Order67G11ElevenRootSmallMiss
import Order67G11ZeroFloor

/-! The equality case has low missed vertices and low private neighbors.
The price of an anchor of small bare degree is kept explicitly. -/
namespace Erdos151.Order67.G11.PureAnchor.Eleven
open Finset SimpleGraph G12 Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y z u v p : Fin 67}

structure Scarce (G : SimpleGraph (Fin 67)) (x : Fin 67) : Prop where
  h4 : G.CliqueFree 4
  cap : ∀ T, Safe G T → T.card ≤ 13
  spare : Spare G
  pure : G.degree x = bareDegree G x
  d : G.degree x = 11
  six : highBareContacts G x ≤ 6
  few : (Z G x).card ≤ 5
  cheap : (∑ z ∈ outsiderSet G x, contactLambda2 G x z) + clipSlack G x < 148

noncomputable def deficit (G : SimpleGraph (Fin 67)) (x : Fin 67) :=
  ∑ y ∈ S G x \ high G x, (5 - bareDegree G y)

namespace Scarce
variable (H : Scarce G x)
include H

theorem exact_cost : (∑ y ∈ S G x, m G x y) + 4 = 2*(Z G x).card := by
  have lb := small_defect H.h4 H.cap H.spare H.pure H.d H.few
  have num : (outsiderSet G x).card = 55 := by
    have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
      ext z
      simp [outsiderSet]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,H.d]
  have total : (∑ y ∈ S G x, m G x y) + (∑ y ∈ S G x, (P G x y).card) = 33 := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _y ∈ S G x, r G x :=
        sum_congr rfl fun _ hy => Nat.sub_add_cancel (card_P H.pure H.cap hy)
      _ = 33 := by rw [sum_const,smul_eq_mul,card_S,r,H.d]
  have := lambda_lower G x
  have := H.cheap
  omega

theorem supported (hz : z ∈ Z G x) : (A G x z).Nonempty := by
  by_contra h
  have e := undominated H.h4 H.cap H.spare H.pure H.d (mem_filter.mp hz).1
    (fun ⟨y,xy,zy⟩ => h ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,zy.symm⟩⟩)
  have := H.cheap
  omega

theorem size : (Z G x).card = 4 ∨ (Z G x).card = 5 := by
  have lim := H.few
  have c := H.exact_cost
  by_contra! no
  have := few_zeros H.h4 H.cap H.spare H.pure H.d (by omega)
  omega

theorem low (hz : z ∈ outsiderSet G x) (q : contactB G x z ≤ 1) :
    bareDegree G z ≤ 5 := by
  by_contra! hi
  have h : z ∈ outsiderSet G x ∩ highSet G :=
    mem_inter.mpr ⟨hz,mem_filter.mpr ⟨mem_univ _,hi⟩⟩
  have slack : 4-contactLambda2 G x z ≤ clipSlack G x :=
    single_le_sum (f:=fun u => 4-contactLambda2 G x u) (fun _ _ => Nat.zero_le _) h
  rw [Ten.pure_cost H.pure] at slack
  have := eleven_floor H.h4 H.cap H.spare H.pure H.d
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

theorem reserve : 2*deficit G x + (∑ y ∈ high G x, m G x y) + 4 ≤ 2*(Z G x).card := by
  have q := reserve_bound H.cap H.pure H.d
  have t := H.six
  have s := six_high H.cap H.pure H.d H.few
  rw [show highBareContacts G x = 6 by omega] at q
  unfold deficit
  omega

end Scarce
end Erdos151.Order67.G11.PureAnchor.Eleven
