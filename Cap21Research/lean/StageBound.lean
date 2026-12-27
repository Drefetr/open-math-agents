import InitialLink
import SurvivorBound

/-! Count endpoints using witnesses at the deletion step. Only edges to
    vertices still live can supply endpoints for a centre in this layer. -/
namespace Erdos151.Adaptive.Component
open Finset SimpleGraph Erdos151.General Erdos151.GeneralContactEstimates Erdos151.GeneralLower
open Erdos151.GeneralLower.PaidDeletion Erdos151.GeneralLower.PaidDeletion.DirectBand
open Erdos151.GeneralLower.Order27
open scoped Classical
noncomputable section

variable {n C q k : ℕ} {β p : ℤ} {G : SimpleGraph (Fin n)}
  {P T U K : Finset (Fin n)} {x z : Fin n} {D : Fin n → Finset (Fin n)}

/-- Each paid centre requires three endpoints. An unpaid vertex in K
    can supply six plus its current excess. Outside K each endpoint
    consumes a separate edge to a live vertex other than x. -/
theorem stage_endpoints (h4 : G.CliqueFree 4) (on : K ⊆ liveSet G P) (x : Fin n) :
    let H := markedGraph G
    9*into H K x ≤ 6*(K.card:ℤ) + cutMass H K ((liveSet G P \ K).erase x) +
      ∑ i ∈ K, extraAt G P i := by
  intro H
  let L := liveSet G P
  let A := K.filter (H.Adj x)
  let V := (L \ K).erase x
  have ak : A ⊆ K := filter_subset _ _
  have adj (y) (hy : y ∈ A) : G.Adj x y := (mem_filter.mp hy).2.1
  have step (y) (hy : y ∈ A) :
      (3:ℤ) ≤ (((K \ A).filter (endpointIn G L x y)).card:ℤ) + into H V y := by
    let S := (K \ A).filter (endpointIn G L x y)
    let B := V.filter (H.Adj y)
    have sub : L.filter (endpointIn G L x y) ⊆ S ∪ B := by
      intro i hi
      obtain ⟨il,e⟩ := mem_filter.mp hi
      by_cases ik : i ∈ K
      · have off : i ∉ A := fun h => e.2.1 (adj i h)
        exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨ik,off⟩,e⟩)
      · exact mem_union_right _ (mem_filter.mpr
          ⟨mem_erase.mpr ⟨e.2.2.1,mem_sdiff.mpr ⟨il,ik⟩⟩,e.1⟩)
    have lb := (three_live_endpoints h4 (on (ak hy)) (adj y hy)).trans (card_le_card sub)
    rw [into_card]
    exact_mod_cast lb.trans (card_union_le S B)
  have supply : (∑ y ∈ A, (((K \ A).filter (endpointIn G L x y)).card:ℤ)) ≤
      6*((K \ A).card:ℤ) + ∑ i ∈ K, extraAt G P i := by
    have cap (i) (hi : i ∈ K \ A) :
        ((A.filter fun y => endpointIn G L x y i).card:ℤ) ≤ 6 + extraAt G P i :=
      live_endpoint_capacity h4 (on (mem_sdiff.mp hi).1) (ak.trans on) adj
    have hi := sum_le_sum cap
    rw [sum_add_distrib,sum_const,nsmul_eq_mul,mul_comm] at hi
    have le : (∑ i ∈ K \ A, extraAt G P i) ≤ ∑ i ∈ K, extraAt G P i :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun i h _ => live_weight_nonneg h4 (on h))
    simp only [← sum_boole] at hi ⊢
    rw [sum_comm]
    exact hi.trans (add_le_add_right le _)
  have outside : (∑ y ∈ A, into H V y) ≤ cutMass H K V :=
    sum_le_sum_of_subset_of_nonneg ak (fun _ _ _ => into_nonneg ..)
  have rest : ((K \ A).card:ℤ) + (A.card:ℤ) = K.card := by
    exact_mod_cast card_sdiff_add_card_eq_card ak
  have total := sum_le_sum step
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at total
  have count : into H K x = (A.card:ℤ) := into_card H K x
  change 9*into H K x ≤ 6*(K.card:ℤ) + cutMass H K V + ∑ i ∈ K, extraAt G P i
  omega

/-- The link inequality for arbitrary nonlive survivors. Each edge
    between layers occurs only at the earlier endpoint's extinction. -/
theorem survivor_link_bound (h4 : G.CliqueFree 4) (u : Survivors G T z U)
    (s : Series C q β G T z D univ k p) :
    let H := markedGraph G
    let R := univ \ T.erase z
    let V := (T.erase z ∩ activeSet G) \ U
    let δ := ∑ x ∈ R, missed G (D x) x
    9*cutMass H U R ≤ 6*(U.card:ℤ) + cutMass H U V + 9*initialExcess G U + 10*δ := by
  intro H R V δ
  let K x := layer G U (D x) x
  let A x := U ∩ liveSet G ((D x).erase x)
  let B x := ((D x) \ T.erase z).erase x
  have local_bound (x) (_ : x ∈ R) :
      9*into H (K x) x ≤ 6*((K x).card:ℤ) + (cutMass H (K x) V +
        cutMass H (K x) (A x) + cutMass H (K x) (B x)) +
        ∑ i ∈ K x, extraAt G (D x) i := by
    have le := live_crossings G U (D x) (T.erase z) x
    exact (stage_endpoints h4 (show K x ⊆ liveSet G (D x) from layer_on) x).trans
      (add_le_add_left (add_le_add_right le _) _)
  have split (f : Fin n → ℤ) : (∑ x ∈ R, ∑ y ∈ K x, f y) = ∑ y ∈ U, f y :=
    (layer_sum_general s u f).trans (by
      rw [root_live,inter_eq_left.mpr (u.sub.trans inter_subset_right)])
  have counts : (∑ x ∈ R, ((K x).card:ℤ)) = U.card := by
    simpa only [sum_const,nsmul_eq_mul,mul_one] using split (fun _ => 1)
  have boundary : (∑ x ∈ R, cutMass H (K x) V) = cutMass H U V := split (into H V)
  have total := sum_le_sum local_bound
  simp only [sum_add_distrib,← mul_sum,counts,boundary] at total
  have edges : 0 ≤ ∑ x ∈ R, cutMass H (K x) (A x) :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => into_nonneg ..
  have energy : 0 ≤ ∑ x ∈ R, ∑ i ∈ K x, extraAt G (D x) i :=
    sum_nonneg fun _ _ => sum_nonneg fun _ h => live_weight_nonneg h4 (layer_on h)
  obtain ⟨eq,le⟩ := future_contacts s u
  have stockLimit := earlier_loss s u
  unfold δ
  rw [← eq]
  linear_combination total + 9*stockLimit + 10*le + 8*edges + 8*energy

#print axioms stage_endpoints
#print axioms survivor_link_bound
end
end Erdos151.Adaptive.Component
