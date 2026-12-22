import Order67ThirteenHighTwelveEightTenP5Degree

/-! The endpoints, middle, and isolates exhaust the family supply in the five-path case. -/
namespace Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame

open Finset SimpleGraph
open ManyHigh (bareRow spokeDeficit)
open TwelveHighUpper (eightTenHighs exclusiveLows omitted_of_positive_low_contacts)

variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} (f : EightTenP5Frame G H)

theorem isolate_card (h8 : (eightTenHighs G H).card = 8) : f.isolateSet.card = 3 := by
  change (eightTenHighs G H \ f.pathSet).card = _
  rw [card_sdiff_of_subset f.path_subset,h8,card_map,card_univ,Fintype.card_fin]

theorem path_vertex_family (i : Fin 5) : f.vertex i ∈ eightTenHighs G H :=
  f.path_subset (mem_map.mpr ⟨i,mem_univ _,rfl⟩)

theorem path_partition_count (J : Finset (Fin 67)) :
    (J ∩ f.pathSet).card + (J ∩ f.isolateSet).card = (J ∩ eightTenHighs G H).card := by
  let P := eightTenHighs G H
  have hd : Disjoint (J ∩ f.pathSet) (J ∩ f.isolateSet) := Finset.disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hx).2
  rw [← card_union_of_disjoint hd,← inter_union_distrib_left]
  change (J ∩ (f.pathSet ∪ (P \ f.pathSet))).card = _
  rw [union_sdiff_of_subset f.path_subset]

theorem middle_requires_deficit (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) {J : Finset (Fin 67)}
    (hJ : G.IsIndepSet J) (hJ12 : J.card = 12) (hJ6 : (J ∩ H).card = 6)
    (hRet : 6 ≤ bareContacts G (J \ H) (f.vertex 2)) (hTot : 8 ≤ bareContacts G J (f.vertex 2)) :
    1 ≤ spokeDeficit G H J := by
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → ElevenHighThirteen.spokes G H x ≠ 7 :=
    fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc
  have hvH : f.vertex 2 ∈ H := (filter_subset _ _) (f.path_vertex_family 2)
  obtain ⟨_,hCount,_⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hvH hJ hJ12 hJ6 hRet hTot
  have hJ2 := omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) (f.vertex 2))
  have hPath := f.path_support_omitting_middle hJ hJ2
  have hIso := card_le_card (inter_subset_right : J ∩ f.isolateSet ⊆ f.isolateSet)
  rw [f.isolate_card h8] at hIso
  have hEq := f.path_partition_count J
  omega

theorem exact_zero_terminal (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (h8 : (eightTenHighs G H).card = 8) :
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ J.card = 12 ∧ (J ∩ H).card = 6 ∧
      (bareRow G (f.vertex 1) ∩ H) ⊆ J ∧ bareContacts G (J \ H) (f.vertex 1) = 6 ∧
      8 ≤ bareContacts G J (f.vertex 1) ∧ spokeDeficit G H J = 0 := by
  classical
  let P := eightTenHighs G H
  let A := f.isolateSet
  let E := ({0,1,2,4} : Finset (Fin 5)).map f.vertex
  let F := P.biUnion (exclusiveLows G H)
  let v := f.vertex 1
  have hA3 : A.card = 3 := f.isolate_card h8
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < A.card by omega)
  obtain ⟨K,hKI,hK12,hK6,hK4,_,_,_,_,_,_,_⟩ := rank_twelve_eight_ten_isolate_terminal ctx hH hAlpha
    (mem_sdiff.mp ha).1 (f.isolates a ha)
  have hUpper := rank_twelve_eight_ten_family_coverage ctx hKI hK12 hK6
  change F.card ≤ 33 + 2 * (K ∩ P).card at hUpper
  change (K ∩ P).card = 4 at hK4
  have hP : P ⊆ H := filter_subset _ _
  obtain ⟨hvH,hv8,hv10⟩ := mem_filter.mp (f.path_vertex_family 1)
  obtain ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hTot,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha hvH hv10 hv8
  refine ⟨J,hJ,hJ12,hJ6,hKeep,hRet,hTot,?_⟩
  by_contra hD
  have hNoQ : ∀ x ∈ H, bareDegree G x = 11 → ElevenHighThirteen.spokes G H x ≠ 7 :=
    fun x hx hb hc => rank_twelve_seven_eleven_impossible ctx hH hAlpha hx hb hc
  have hDisj : (P : Set (Fin 67)).PairwiseDisjoint (exclusiveLows G H) := by
    intro x hx y hy hxy
    exact Finset.disjoint_left.mpr fun l hlx hly => hxy.symm
      ((mem_filter.mp hlx).2.2 y (hP hy) (mem_filter.mp hly).2.1)
  have hEsub : E ⊆ f.pathSet := map_subset_map.mpr (subset_univ _)
  have hAP : A ⊆ P := sdiff_subset
  have hEP : E ⊆ P := hEsub.trans f.path_subset
  let w (x : Fin 67) := (4 : ℕ) + (if x ∈ A then 2 else 0) + (if x ∈ E then 1 else 0)
  have hWeighted (x : Fin 67) (hx : x ∈ P) : w x ≤ (exclusiveLows G H x).card := by
    obtain ⟨hxH,hx8,hx10⟩ := mem_filter.mp hx
    obtain ⟨L,hL,hL12,hL6,hLKeep,hLRet,hLTotal,_⟩ := rank_twelve_eight_ten_terminal ctx hH hAlpha hxH hx10 hx8
    have hBase := rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha hxH hL hL12 hL6 hLRet.ge
    obtain ⟨_,hCount,_⟩ := rank_twelve_eight_ten_terminal_p_count ctx hH hAlpha hNoQ hxH hL hL12 hL6 hLRet.ge hLTotal
    have hOutside := rank_twelve_eight_ten_terminal_outside_bound hLKeep hL6 hCount
    by_cases xA : x ∈ A
    · have xE : x ∉ E := fun h => (mem_sdiff.mp xA).2 (hEsub h)
      have hTwo := rank_twelve_eight_ten_isolate_neighbor_pair_card hx (f.isolates x xA)
      change bareContacts G (H \ eightTenHighs G H) x = 2 at hTwo
      simp only [w,xA,xE,if_true,if_false,add_zero]
      omega
    · by_cases xE : x ∈ E
      · obtain ⟨i,hi,rfl⟩ := mem_map.mp xE
        have hi' : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 4 := by simpa using hi
        have hLow : 5 ≤ (exclusiveLows G H (f.vertex i)).card := by
          rcases hi' with rfl | rfl | rfl | rfl
          · have h := f.path_endpoint_exterior_positive (i := 0) (Or.inl rfl)
            omega
          · have h := rank_twelve_eight_ten_terminal_exclusive ctx hH hAlpha hvH hJ hJ12 hJ6 hRet.ge
            omega
          · have h := f.middle_requires_deficit ctx hH hAlpha h8 hL hL12 hL6 hLRet.ge hLTotal
            omega
          · have h := f.path_endpoint_exterior_positive (i := 4) (Or.inr rfl)
            omega
        simpa [w,xA,xE] using hLow
      · simp only [w,xA,xE,if_false,add_zero]
        omega
  have hSum := sum_le_sum hWeighted
  change (∑ x ∈ P, w x) ≤ _ at hSum
  rw [← card_biUnion hDisj] at hSum
  have hE4 : E.card = 4 := by
    change (({0,1,2,4} : Finset (Fin 5)).map f.vertex).card = 4
    rw [card_map]
    decide
  have hAeq : P.filter (· ∈ A) = A := by ext x; exact mem_filter.trans ⟨And.right,fun h => ⟨hAP h,h⟩⟩
  have hEeq : P.filter (· ∈ E) = E := by ext x; exact mem_filter.trans ⟨And.right,fun h => ⟨hEP h,h⟩⟩
  have hwSum : (∑ x ∈ P, w x) = 42 := by
    change P.card = 8 at h8
    simp only [w,sum_add_distrib,sum_const,smul_eq_mul,← sum_filter,hAeq,hEeq,h8,hA3,hE4]
  change _ ≤ F.card at hSum
  omega

#print axioms exact_zero_terminal
end Erdos151.Order67.RankTwelveCrossing.EightTenP5Frame
