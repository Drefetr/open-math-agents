import Order67G11TenRoot

/-! High outsiders receive four units after clipping. A low outsider
with any bare contact into the neighborhood receives at least two. -/
namespace Erdos151.Order67.G11.PureAnchor
open Finset SimpleGraph G12
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x : Fin 67}

theorem clipped_count (G : SimpleGraph (Fin 67)) (x : Fin 67) :
    2*(outsiderSet G x).card + 2*(outsiderSet G x ∩ highSet G).card ≤
      (∑ z ∈ outsiderSet G x, contactLambda2 G x z) + clipSlack G x + 2*(Z G x).card := by
  have each (z) (hz : z ∈ outsiderSet G x) :
      2 + (if z ∈ highSet G then 2 else 0) ≤ contactLambda2 G x z +
        (if z ∈ highSet G then 4-contactLambda2 G x z else 0) +
          (if z ∈ Z G x then 2 else 0) := by
    by_cases hi : z ∈ highSet G
    · rw [if_pos hi,if_pos hi]
      omega
    rw [if_neg hi,if_neg hi]
    by_cases zero : z ∈ Z G x
    · rw [if_pos zero]
      omega
    have hit : ∃ a ∈ S G x, Bare G a z := by
      by_contra! no
      exact zero (mem_filter.mpr ⟨hz,no⟩)
    obtain ⟨a,ha,az⟩ := hit
    have pos : 0 < contactB G x z := card_pos.mpr
      ⟨a,mem_filter.mpr ⟨ha,az.1.symm,fun ⟨w,u,v⟩ => az.2 ⟨w,v,u⟩⟩⟩
    unfold contactLambda2
    omega
  have q := sum_le_sum each
  have eq : (outsiderSet G x).filter (· ∈ Z G x) = Z G x := by
    ext z
    exact mem_filter.trans (and_iff_right_of_imp fun h => (mem_filter.mp h).1)
  simp only [sum_add_distrib,← sum_filter,eq,filter_mem_eq_inter,sum_const,smul_eq_mul] at q
  unfold clipSlack
  omega

theorem pure_out_high (pure : G.degree x = bareDegree G x) :
    highCount G ≤ 1 + highBareContacts G x + (outsiderSet G x ∩ highSet G).card := by
  let B := (highSet G).filter (Bare G x)
  have sub : highSet G ⊆ insert x B ∪ (outsiderSet G x ∩ highSet G) := by
    intro z hz
    by_cases e : z = x
    · exact mem_union_left _ (mem_insert.mpr (.inl e))
    by_cases a : G.Adj x z
    · exact mem_union_left _ (mem_insert.mpr (.inr
        (mem_filter.mpr ⟨hz,spoke pure ((G.mem_neighborFinset _ _).mpr a)⟩)))
    exact mem_union_right _ (mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,e,a⟩,hz⟩)
  have q := (card_le_card sub).trans (card_union_le _ _)
  have := card_insert_le x B
  change (highSet G).card ≤ 1 + B.card + _
  omega

namespace Ten

theorem ten_clip_estimate (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (many : 19 + highBareContacts G x ≤ highCount G) :
    124 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x := by
  by_cases small : (Z G x).card ≤ 12
  · have num : (outsiderSet G x).card = 56 := by
      have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
        ext z
        simp [outsiderSet]
      rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
        card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,d]
    have := clipped_count G x
    have := pure_out_high pure
    omega
  by_cases all : ∀ z ∈ Z G x, ∃ y, G.Adj x y ∧ G.Adj z y
  · have pos (z) (hz : z ∈ Z G x) : 1 ≤ a G x z := by
      obtain ⟨y,xy,zy⟩ := all z hz
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,zy.symm⟩⟩
    have R : Root G x := ⟨h4,cap,pure,d,pos⟩
    have := R.contact
    by_contra! bad
    have C : Tight G x 11 := ⟨R,by omega,local_of_tested tested⟩
    exact C.big_impossible (by decide) (by omega)
  obtain ⟨z,h⟩ := not_forall.mp all
  obtain ⟨hz,none⟩ := Classical.not_imp.mp h
  have := undominated h4 cap spare pure d (mem_filter.mp hz).1 none
  omega

theorem pure_ten_clipped (h4 : G.CliqueFree 4) (cap : ∀ U, Safe G U → U.card ≤ 13)
    (spare : Spare G) (pure : G.degree x = bareDegree G x) (d : G.degree x = 10)
    (hc : 25 ≤ highCount G) (t : highBareContacts G x ≤ 6) :
    124 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + clipSlack G x :=
  ten_clip_estimate h4 cap spare pure d (by omega)

#print axioms pure_ten_clipped
end Ten
end Erdos151.Order67.G11.PureAnchor
