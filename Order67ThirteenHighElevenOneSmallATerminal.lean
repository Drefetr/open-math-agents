import Order67ThirteenHighElevenOneStarCap
import Order67ThirteenHighElevenOneAStart
import Order67ThirteenHighElevenOneTenSixLowPeers

/-! The local ten-set profile at a small grade-eleven star. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_small_star_a_terminal
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp3 : spokes G H p ≤ 3) (huS : u ∈ H.filter (Bare G p))
    (hu9 : bareDegree G u = 9) (hu7 : spokes G H u = 7) :
    let W := (H \ insert p (isolates G H)) \ H.filter (Bare G p)
    ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ p ∈ J ∧ (J ∩ W).card = 2 ∧
      (∀ x ∈ J ∩ W, ¬ (bareDegree G x = 10 ∧ spokes G H x = 6)) ∧
      20 ≤ (∑ x ∈ J ∩ W, bareDegree G x) ∧
      (∑ x ∈ J ∩ W, (7 - spokes G H x)) ≤ 1 + spokes G H p := by
  intro W
  obtain ⟨huH,hpu⟩ := mem_filter.mp huS
  have hup : Bare G u p := ⟨hpu.1.symm,fun ⟨z,huz,hzp⟩ => hpu.2 ⟨z,hzp,huz⟩⟩
  obtain ⟨J,hJ,hJ10,hF4,_,hδ,hKeep,hB⟩ :=
    rank_eleven_one_eight_a_successor c hH hAlpha hOne huH hu9 hu7 hp hup hp3
  have hpJ := hKeep (mem_filter.mpr ⟨hp,hup⟩)
  let U := isolates G H
  let F := J ∩ H
  let V := J ∩ U
  let Z := J ∩ W
  obtain ⟨hpU,_,_,hW,_,hAdj⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change p ∉ U at hpU
  change W.card = spokes G H p at hW
  have hpW : p ∉ W := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_insert_self _ _)
  have hDis : Disjoint V Z := disjoint_left.mpr fun x hx hy =>
    (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hy).2).1).2 (mem_insert_of_mem (mem_inter.mp hx).2)
  have hpVZ : p ∉ V ∪ Z := by
    simp only [V,Z,mem_union,mem_inter,not_or]
    exact ⟨fun h => hpU h.2,fun h => hpW h.2⟩
  have hF : F = insert p (V ∪ Z) := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxJ,hxH⟩ := mem_inter.mp hx
      by_cases hxp : x = p
      · exact mem_insert.mpr (Or.inl hxp)
      · by_cases hxU : x ∈ U
        · exact mem_insert_of_mem (mem_union_left _ (mem_inter.mpr ⟨hxJ,hxU⟩))
        · have hxS : x ∉ H.filter (Bare G p) := fun h => hJ hpJ hxJ (fun he => hxp he.symm) (mem_filter.mp h).2.1
          have hxW : x ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hxH,
            fun h => (mem_insert.mp h).elim hxp hxU⟩,hxS⟩
          exact mem_insert_of_mem (mem_union_right _ (mem_inter.mpr ⟨hxJ,hxW⟩))
    · intro hx
      rcases mem_insert.mp hx with rfl | h
      · exact mem_inter.mpr ⟨hpJ,hp⟩
      · rcases mem_union.mp h with h | h
        · exact mem_inter.mpr ⟨(mem_inter.mp h).1,isolates_subset (mem_inter.mp h).2⟩
        · obtain ⟨hxJ,hxW⟩ := mem_inter.mp h
          exact mem_inter.mpr ⟨hxJ,(mem_sdiff.mp (mem_sdiff.mp hxW).1).1⟩
  have hFC : F.card = 4 := hF4
  rw [hF,card_insert_of_notMem hpVZ,card_union_of_disjoint hDis] at hFC
  have hV1 : V.card ≤ 1 := (card_le_card inter_subset_right).trans_eq hOne
  have hIso := rank_eleven_one_eight_high_isolation c hH hAlpha hOne
  have hVsum : (∑ x ∈ V, bareDegree G x) = V.card * 8 := by
    calc
      _ = ∑ _x ∈ V, (8 : ℕ) := sum_congr rfl fun x hx =>
        rank_eleven_isolated_high_grade_eight hIso (mem_inter.mp hx).2
      _ = _ := by rw [sum_const,smul_eq_mul]
  have hSum := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hSum
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ F, bareDegree G x) = _ at hSum
  rw [hF,sum_insert hpVZ,hp11,sum_union hDis,hVsum] at hSum
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hCard := card_sdiff_add_card_inter J H
  let S := H.filter (Bare G p)
  have hZsub : Z ⊆ W := inter_subset_right
  have hZ2 : 2 ≤ Z.card := by omega
  have hW3 : W.card ≤ 3 := by omega
  have hNoP (x : Fin 67) (hx : x ∈ Z) : ¬ (bareDegree G x = 10 ∧ spokes G H x = 6) := by
    intro ⟨hx10,hx6⟩
    obtain ⟨hxJ,hxW⟩ := mem_inter.mp hx
    have hxH := (mem_sdiff.mp (mem_sdiff.mp hxW).1).1
    let R := H.filter (Bare G x)
    let T := R.filter (fun z => bareDegree G z ≤ 9)
    have hR : R.card = 4 := by
      obtain ⟨hCut,hEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
      rw [hEq,hx10,hx6] at hCut
      change R.card + 6 = 10 at hCut
      omega
    have hSub : R ⊆ T ∪ (W \ Z) := by
      intro y hy
      obtain ⟨hyH,hxy⟩ := mem_filter.mp hy
      by_cases hyS : y ∈ S
      · exact mem_union_left _ (mem_filter.mpr
          ⟨hy,rank_eleven_one_eight_star_grade_cap c hH hAlpha hOne hp hp11 hyS⟩)
      · have hyp : y ≠ p := fun he =>
          (mem_sdiff.mp hxW).2 ((hAdj x hxH).mp (he ▸ hxy.1).symm)
        have hyU : y ∉ U := fun h => hIso y h x hxH hxy.1.symm
        have hyW : y ∈ W := mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hyH,
          fun h => (mem_insert.mp h).elim hyp hyU⟩,hyS⟩
        have hyZ : y ∉ Z := fun h => hJ hxJ (mem_inter.mp h).1 hxy.1.ne hxy.1
        exact mem_union_right _ (mem_sdiff.mpr ⟨hyW,hyZ⟩)
    have hCap := (card_le_card hSub).trans (card_union_le _ _)
    rw [hR,card_sdiff_of_subset hZsub] at hCap
    exact rank_eleven_one_eight_ten_six_three_low_grade_peers_impossible
      c hH hAlpha hOne hxH hx10 hx6 (show 3 ≤ T.card by omega)
  let d := fun x => 7 - spokes G H x
  have hDef := sum_sdiff (f := d) (inter_subset_left : J ∩ H ⊆ J)
  have hVzero : (∑ x ∈ V, d x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have he := (mem_filter.mp (mem_inter.mp hx).2).2
    simp [d,he]
  change (∑ x ∈ F, d x) ≤ 5 + 3 * V.card at hδ
  rw [hF,sum_insert hpVZ,sum_union hDis,hVzero,zero_add] at hδ
  have hpDef : d p = 7 - spokes G H p := rfl
  have hk1 : V.card = 1 := by
    by_contra h0
    have hZ3 : Z.card = 3 := by omega
    have hSmall (x : Fin 67) (hx : x ∈ Z) : bareDegree G x ≤ 9 := by
      have hxH := (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp hx).2).1).1
      have hMax := (bare_degree_le_independence_number G x).trans_eq hAlpha
      have hDx := single_le_sum (s := Z) (f := d) (fun _ _ => Nat.zero_le _) hx
      change 7 - spokes G H x ≤ _ at hDx
      by_contra! h
      rcases (show bareDegree G x = 10 ∨ bareDegree G x = 11 by omega) with he | he
      · have h6 := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH he
        exact hNoP x hx ⟨he,by omega⟩
      · have h4 := rank_eleven_one_eight_grade_eleven_spokes_le_four c hH hAlpha hOne hxH he
        omega
    have hZsum := sum_le_sum (s := Z) (g := fun _ => 9) hSmall
    rw [sum_const,smul_eq_mul,hZ3] at hZsum
    omega
  have hZeq : Z.card = 2 := by omega
  have h20 : 20 ≤ (∑ x ∈ Z, bareDegree G x) := by omega
  refine ⟨J,hJ,hpJ,hZeq,hNoP,h20,?_⟩
  change (∑ x ∈ Z, d x) ≤ 1 + spokes G H p
  omega

#print axioms rank_eleven_one_eight_small_star_a_terminal
end Erdos151.Order67
