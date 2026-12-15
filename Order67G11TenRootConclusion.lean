import Order67G11TenRootBig
import Order67G11TenRootCount
import Order67G11TenRootInsert
import Order67G11TenRootTransport

/-! Projected estimates imply contact floors at degree ten. The two
possible budgets for private defects differ by one. -/
namespace Erdos151.Order67.G11.PureAnchor.Ten
open G12 Finset SimpleGraph Erdos151.Order67.G11.PureAnchor.Small
open scoped Classical
variable {G : SimpleGraph (Fin 67)} {x y u v z : Fin 67}

theorem Root.defect (R : Root G x) (b : LocalBound) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 11 := by
  by_cases small : (Z G x).card ≤ 9
  · exact R.few small
  by_contra! bad
  have C : Tight G x 12 := ⟨R,by omega,b⟩
  by_cases medium : (Z G x).card ≤ 12
  · exact C.generic_small (by decide) (by omega) medium
  exact C.big_impossible (by decide) (by omega)

theorem Root.defect_four (R : Root G x) (b : LocalBound) (t : highBareContacts G x ≤ 4) :
    2*(Z G x).card ≤ (∑ y ∈ S G x, m G x y) + 10 := by
  obtain ⟨lo,f⟩ := four_anchors R.cap R.pure R.d t
  by_contra! bad
  have C : Tight G x 11 := ⟨R,by omega,b⟩
  by_cases medium : (Z G x).card ≤ 12
  · exact C.four_small (by decide) f lo medium
  exact C.big_impossible (by decide) (by omega)

theorem Root.contact (R : Root G x) :
    144 + 2*(∑ y ∈ S G x, m G x y) ≤
      (∑ v ∈ outsiderSet G x, contactLambda2 G x v) + 4*(Z G x).card := by
  have num : (outsiderSet G x).card = 56 := by
    have eq : outsiderSet G x = univ \ insert x (G.neighborFinset x) := by
      ext z
      simp [outsiderSet]
    rw [eq,card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin,
      card_insert_of_notMem (by simp),card_neighborFinset_eq_degree,R.d]
  have total := sum_congr rfl (fun y hy => R.parts (y:=y) hy)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_S,R.d] at total
  have := lambda_lower G x
  omega

theorem contact_of_tested (tst : Tested) (h4 : G.CliqueFree 4)
    (cap : ∀ U, Safe G U → U.card ≤ 13) (spare : Spare G)
    (pure : G.degree x = bareDegree G x) (d : G.degree x = 10) :
    122 ≤ (∑ v ∈ outsiderSet G x, contactLambda2 G x v) ∧
    (highBareContacts G x ≤ 4 → 124 ≤ ∑ v ∈ outsiderSet G x, contactLambda2 G x v) := by
  by_cases all : ∀ z ∈ Z G x, ∃ y, G.Adj x y ∧ G.Adj z y
  · have pos (z) (hz : z ∈ Z G x) : 1 ≤ a G x z := by
      obtain ⟨y,xy,zy⟩ := all z hz
      exact card_pos.mpr ⟨y,mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr xy,zy.symm⟩⟩
    have R : Root G x := ⟨h4,cap,pure,d,pos⟩
    have b : LocalBound := local_of_tested tst
    have := R.contact
    constructor
    · have := R.defect b
      omega
    · intro t
      have := R.defect_four b t
      omega
  obtain ⟨z,h⟩ := not_forall.mp all
  obtain ⟨hz,none⟩ := Classical.not_imp.mp h
  have := undominated h4 cap spare pure d (mem_filter.mp hz).1 none
  omega

#print axioms contact_of_tested
end Erdos151.Order67.G11.PureAnchor.Ten
