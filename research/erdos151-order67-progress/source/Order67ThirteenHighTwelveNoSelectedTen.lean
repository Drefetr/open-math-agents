import Order67ThirteenHighTwelveBareSupport
import Order67ThirteenHighTwelveNoEightNoAGradeTenMaximumSupport

/-! A zero-mark maximum twelve contains no grade-ten vertex when (9,7) is absent. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open scoped Classical

theorem rank_twelve_no_mark_no_selected_ten {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7)
    (hNoA : ∀ v ∈ H, bareDegree G v = 9 → spokes G H v ≠ 7)
    (hI : G.IsIndepSet I) (hn : I.card = 12) : ∀ x ∈ I ∩ H, bareDegree G x ≤ 9 := by
  intro x hx
  let S := I ∩ H
  let O := H \ S
  have hxS : x ∈ S := hx
  have hxH := (mem_inter.mp hx).2
  have hSH : S ⊆ H := inter_subset_right
  have hOS : O.card + S.card = 13 := by
    change (H \ S).card + _ = _
    rw [card_sdiff_of_subset hSH,← hH]
    exact Nat.sub_add_cancel (card_le_card hSH)
  by_contra! hBig
  have hTop := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hxH
  have hb : bareDegree G x = 10 := by omega
  have hSmall : S.card ≤ 8 := by
    by_contra! ht
    exact (by omega : ¬ bareDegree G x ≤ 9)
      ((rank_twelve_no_eight_noA_maximum_budget ctx hH hAlpha hSp hNoA hI hn).2.2 ht x hx)
  let z : LocalEndpoint.Endpoint G H I :=
    ⟨I,0,hI,ordinary_local_of_maximum_independent hI (hn.trans hAlpha.symm),.refl I⟩
  have hFloor : z.floor = 84 := by simp [LocalEndpoint.Endpoint.floor,z,hn]
  have hMark : z.markCount = 0 := by
    have hEmpty : z.marks = ∅ := eq_empty_iff_forall_notMem.mpr (fun v hv => by
      obtain ⟨hvH,hv8⟩ := mem_filter.mp hv
      have := hSp v hvH
      omega)
    simp [LocalEndpoint.Endpoint.markCount,hEmpty]
  have hO : H \ I = O := by ext v; simp [O,S]
  have hBudget := z.all_high_shortages ctx hH
  rw [hFloor,hMark] at hBudget
  change 84 + (∑ v ∈ S, (7 - spokes G H v)) + z.lowExcess +
    (∑ y ∈ H \ I, (2 - bareContacts G S y)) ≤ 5*I.card+26+0 at hBudget
  rw [hO,hn,← sum_erase_add S (fun v => 7 - spokes G H v) hxS] at hBudget
  have hc := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hxH hb
  have hc5 : spokes G H x = 5 := by omega
  have hClear : (∑ v ∈ S.erase x, (7-spokes G H v)) = 0 := by omega
  have hMiss : (∑ y ∈ O, (2-bareContacts G S y)) = 0 := by omega
  have hEach (v : Fin 67) (hv : v ∈ S.erase x) : bareContacts G O v ≤ 1 := by
    have h1 := single_le_sum (s := S.erase x) (f := fun u => 7-spokes G H u) (fun _ _ => Nat.zero_le _) hv
    have hvH := hSH (mem_erase.mp hv).2
    have h7 := hSp v hvH
    have h9 := hNoA v hvH
    have h10 := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hvH
    have ht := rank_twelve_no_eight_high_grade_le_ten ctx hH hAlpha hSp hvH
    have hTot := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) v
    have hLe : bareContacts G O v ≤ bareContacts G H v := card_le_card (filter_subset_filter _ sdiff_subset)
    omega
  have hTwo (v : Fin 67) (hv : v ∈ O) : 2 ≤ bareContacts G S v := by
    have hh := single_le_sum (s := O) (f := fun u => 2-bareContacts G S u) (fun _ _ => Nat.zero_le _) hv
    omega
  have hxRow : O.filter (Bare G x) = H.filter (Bare G x) := by
    ext v
    simp only [mem_filter,O,mem_sdiff]
    constructor
    · rintro ⟨⟨hv,_⟩,h⟩; exact ⟨hv,h⟩
    · rintro ⟨hv,h⟩
      exact ⟨⟨hv,fun hvS => hI (mem_inter.mp hx).1 (mem_inter.mp hvS).1 h.1.ne h.1⟩,h⟩
  have hx5 : bareContacts G O x = 5 := by
    have hh := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
    have hxEq : bareContacts G O x = bareContacts G H x := congrArg card hxRow
    omega
  obtain ⟨y,hyH,hy10,hxy⟩ := rank_twelve_no_eight_noA_grade_ten_five_has_grade_ten_mate
    ctx hH hAlpha hSp hNoA hxH hb hc5
  have hyO : y ∈ O := mem_sdiff.mpr ⟨hyH,fun hy => hI (mem_inter.mp hx).1 (mem_inter.mp hy).1 hxy.1.ne hxy.1⟩
  have hDis : Disjoint (O.filter (Bare G x)) (O.filter (Bare G y)) :=
    disjoint_left.mpr (fun v hvx hvy => hxy.2 ⟨v,(mem_filter.mp hvx).2.1.symm,(mem_filter.mp hvy).2.1.symm⟩)
  have hRoom := card_le_card (union_subset (filter_subset (Bare G x) O) (filter_subset (Bare G y) O))
  rw [card_union_of_disjoint hDis] at hRoom
  change bareContacts G O x + bareContacts G O y ≤ O.card at hRoom
  have hySp := rank_twelve_no_eight_grade_ten_spokes_le_five ctx hH hAlpha hSp hyH hy10
  have hyDeg := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
  have hyPart := bareContacts_partition (G := G) (I := H) (H := S) y
  rw [inter_eq_right.mpr hSH] at hyPart
  change bareContacts G O y + bareContacts G S y = bareContacts G H y at hyPart
  have hUpper := sum_le_sum hEach
  have hLower := sum_le_sum (s := O.erase y) (fun v hv => hTwo v (mem_erase.mp hv).2)
  simp only [sum_const,smul_eq_mul,mul_one,card_erase_of_mem hxS] at hUpper
  simp only [sum_const,smul_eq_mul,card_erase_of_mem hyO] at hLower
  have hSum := sum_bareContacts_comm (G := G) S O
  rw [← sum_erase_add S (bareContacts G O) hxS,← sum_erase_add O (bareContacts G S) hyO] at hSum
  have hsPos := card_pos.mpr ⟨x,hxS⟩
  have hoPos := card_pos.mpr ⟨y,hyO⟩
  omega

#print axioms rank_twelve_no_mark_no_selected_ten
end Erdos151.Order67
