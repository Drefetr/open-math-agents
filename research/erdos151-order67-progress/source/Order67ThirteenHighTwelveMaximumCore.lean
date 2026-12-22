import Order67ThirteenHighTwelveNoSelectedTen

/-! A maximum twelve leaves at most five omitted highs and at most two selected nonleaves. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_no_mark_maximum_core {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hn : I.card = 12) :
    let S := I ∩ H
    let O := H \ I
    8 ≤ S.card ∧ O.card ≤ 5 ∧ (S.filter (fun x => 2 ≤ bareContacts G H x)).card ≤ 2 ∧
    (∀ x ∈ S, bareDegree G x ≤ 9 ∧ bareContacts G H x ≤ 4) ∧
    (∑ v ∈ S, (7-spokes G H v)) + (∑ y ∈ O, (2-bareContacts G S y)) ≤ 2 := by
  intro S O
  let z : LocalEndpoint.Endpoint G H I :=
    ⟨I,0,hI,ordinary_local_of_maximum_independent hI (hn.trans hAlpha.symm),.refl I⟩
  let D := ∑ v ∈ S, (7-spokes G H v)
  let U := ∑ y ∈ O, (2-bareContacts G S y)
  have hFloor : z.floor = 84 := by simp [LocalEndpoint.Endpoint.floor,z,hn]
  have hMark : z.markCount = 0 := by
    have hEmpty : z.marks = ∅ := eq_empty_iff_forall_notMem.mpr (fun v hv => by
      obtain ⟨hvH,hv8⟩ := mem_filter.mp hv
      have := hSp v hvH
      omega)
    simp [LocalEndpoint.Endpoint.markCount,hEmpty]
  have hAll := z.all_high_shortages ctx hH
  rw [hFloor,hMark] at hAll
  change 84+D+z.lowExcess+U ≤ 5*I.card+26+0 at hAll
  have hDU : D+U ≤ 2 := by omega
  have hCap := rank_twelve_no_mark_no_selected_ten ctx hH hAlpha hSp hNoA hI hn
  have hPoint (x : Fin 67) (hx : x ∈ S) :
      bareContacts G H x ≤ 1+2*(7-spokes G H x) ∧
      (if 2 ≤ bareContacts G H x then 1 else 0) ≤ 7-spokes G H x := by
    have hv := (mem_inter.mp hx).2
    have hCut := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
    have h9 := hCap x hx
    have h7 := hSp x hv
    have hA := hNoA x hv
    split_ifs <;> omega
  have hCount := sum_le_sum (fun x hx => (hPoint x hx).2)
  rw [← sum_filter,sum_const,smul_eq_mul,mul_one] at hCount
  change (S.filter (fun x => 2 ≤ bareContacts G H x)).card ≤ D at hCount
  have hEdges := sum_le_sum (s := S) (fun x hx =>
    (show bareContacts G O x ≤ bareContacts G H x from
      card_le_card (filter_subset_filter _ sdiff_subset)).trans (hPoint x hx).1)
  rw [sum_bareContacts_comm,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum] at hEdges
  change (∑ y ∈ O, bareContacts G S y) ≤ S.card+2*D at hEdges
  have hCross := sum_bareContacts_add_shortage_eq_twice_card_add_excess (G := G) S O
  change (∑ y ∈ O, bareContacts G S y)+U = 2*O.card+_ at hCross
  have hSize := card_sdiff_add_card_inter H I
  rw [inter_comm,hH] at hSize
  change O.card + S.card = 13 at hSize
  refine ⟨by omega,by omega,by omega,?_,hDU⟩
  intro x hx
  have h9 := hCap x hx
  have hIndividual := single_le_sum (s := S) (f := fun y => 7-spokes G H y) (fun _ _ => Nat.zero_le _) hx
  change 7-spokes G H x ≤ D at hIndividual
  have hCut := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  exact ⟨h9,by omega⟩

#print axioms rank_twelve_no_mark_maximum_core
end Erdos151.Order67
