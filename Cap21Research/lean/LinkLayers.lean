import InitialLink

/-! Count only endpoints of edges outside the deleting vertex’s neighbourhood. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G Q : SimpleGraph (Fin n)}
  {P T U K A R : Finset (Fin n)} {x y z : Fin n} {D : Fin n → Finset (Fin n)}

/-- The three endpoints per paid centre can use unpaid positions
    of the same layer, boundary edges or missed contacts. -/
theorem endpoint_layer (h4 : G.CliqueFree 4) (u : Eligible G T z U)
    (xr : x ∈ R) (cover : ∀ j ∈ activeSet G, j ∈ T.erase z ∩ activeSet G ∨ j ∈ R) :
    let H := markedGraph G
    let V := (T.erase z ∩ activeSet G) \ U
    let K := layer G U P x
    let a := into H K x
    9*a ≤ 6*(K.card:ℤ) + cutMass H K V + (cutMass H K R - a) := by
  intro H V K a
  let A := K.filter (H.Adj x)
  have ak : A ⊆ K := filter_subset _ _
  have ku : K ⊆ U := fun _ h => (mem_inter.mp (mem_sdiff.mp h).1).1
  have on : K ⊆ activeSet G := ku.trans (u.sub.trans inter_subset_right)
  have adj (y) (hy : y ∈ A) : G.Adj x y := (mem_filter.mp hy).2.1
  have count : a = (A.card:ℤ) := into_card H K x
  have step (y) (hy : y ∈ A) :
      (3:ℤ) ≤ (((K \ A).filter (endpoint G x y)).card:ℤ) +
        into H V y + into H (R.erase x) y := by
    let S := (K \ A).filter (endpoint G x y)
    let B := V.filter (H.Adj y)
    let D := (R.erase x).filter (H.Adj y)
    have sub : (activeSet G).filter (endpoint G x y) ⊆ S ∪ B ∪ D := by
      intro i hi
      obtain ⟨ia,e⟩ := mem_filter.mp hi
      rcases cover i ia with stay|gone
      · apply mem_union_left
        by_cases iu : i ∈ U
        · have inside : i ∈ K := layer_closed h4 u (ak hy) iu e.1
          have off : i ∉ A := fun h => e.2.1 (adj i h)
          exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨inside,off⟩,e⟩)
        · exact mem_union_right _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨stay,iu⟩,e.1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨mem_erase.mpr ⟨e.2.2.1,gone⟩,e.1⟩)
    have lb := (three_endpoints h4 (on (ak hy)) (adj y hy)).trans (card_le_card sub)
    have bound := (lb.trans (card_union_le _ _)).trans (Nat.add_le_add_right (card_union_le S B) _)
    rw [into_card,into_card]
    exact_mod_cast bound
  have supply : (∑ y ∈ A, (((K \ A).filter (endpoint G x y)).card:ℤ)) ≤
      6*((K \ A).card:ℤ) := by
    have cap (i) (hi : i ∈ K \ A) :
        ((A.filter fun y => endpoint G x y i).card:ℤ) ≤ 6 := by
      have hu := ku (mem_sdiff.mp hi).1
      exact_mod_cast endpoint_capacity h4 (on (mem_sdiff.mp hi).1) (u.eight i hu)
        (ak.trans on) adj
    have hi := sum_le_sum cap
    rw [sum_const,nsmul_eq_mul,mul_comm] at hi
    simp only [← sum_boole] at hi ⊢
    rw [sum_comm]
    exact hi
  have le (B : Finset (Fin n)) : cutMass H A B ≤ cutMass H K B :=
    sum_le_sum_of_subset_of_nonneg ak (fun _ _ _ => into_nonneg ..)
  have split : cutMass H K (R.erase x) + a = cutMass H K R := by
    rw [cross_comm H K R,cross_comm H K (R.erase x)]
    exact sum_erase_add R (into H K) xr
  have rest : ((K \ A).card:ℤ) + (A.card:ℤ) = K.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ak
  have total := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,sum_add_distrib] at total
  have one := le V
  have two := le (R.erase x)
  unfold cutMass at one two split ⊢
  omega

#print axioms endpoint_layer
end
end Erdos151.Adaptive.Component
