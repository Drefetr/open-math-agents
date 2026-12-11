import Order67ThirteenHighElevenOneFourSpokeRemainder

/-! A four-high local ten-set selecting the hub has the isolate and two grade-ten residual highs. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_eleven_one_eight_four_spoke_local_rows
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hOne : (isolates G H).card = 1) (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hp4 : spokes G H p = 4) (hJ : G.IsIndepSet J) (hJ10 : J.card = 10)
    (hF4 : (J ∩ H).card = 4) (hpJ : p ∈ J)
    (hB : 69 ≤ (∑ x ∈ J, bareDegree G x)) :
    let W := (H \ insert p (isolates G H)) \ H.filter (Bare G p)
    (J ∩ W).card = 2 ∧ (J ∩ isolates G H).card = 1 ∧
      (∀ x ∈ J ∩ W, bareDegree G x = 10) ∧ (∑ x ∈ J, bareDegree G x) ≤ 69 := by
  intro W
  let U := isolates G H
  let F := J ∩ H
  let V := J ∩ U
  let Z := J ∩ W
  obtain ⟨hpU,_,_,hW,_,_⟩ := rank_eleven_one_eight_grade_eleven_high_split c hH hAlpha hOne hp hp11
  change p ∉ U at hpU
  change W.card = spokes G H p at hW
  rw [hp4] at hW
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
  obtain ⟨_,hRest⟩ := rank_eleven_one_eight_four_spoke_remainder c hH hAlpha hOne hp hp11 hp4
  have hGrade (x : Fin 67) (hx : x ∈ Z) : bareDegree G x ≤ 10 :=
    (hRest x (mem_inter.mp hx).2).2.2
  have hZcap := sum_le_sum (s := Z) (g := fun _ => 10) hGrade
  rw [sum_const,smul_eq_mul] at hZcap
  have hk1 : V.card = 1 := by
    by_contra h0
    have hZ3 : Z.card = 3 := by omega
    have hZsub : Z ⊆ W := inter_subset_right
    have hZsmall (x : Fin 67) (hx : x ∈ Z) : bareDegree G x ≤ 9 := by
      have hxW := (mem_inter.mp hx).2
      have hxJ := (mem_inter.mp hx).1
      have hN : W.filter (Bare G x) ⊆ W \ Z := by
        intro y hy
        obtain ⟨hyW,hxy⟩ := mem_filter.mp hy
        exact mem_sdiff.mpr ⟨hyW,fun h => hJ hxJ (mem_inter.mp h).1 hxy.1.ne hxy.1⟩
      have hn := card_le_card hN
      rw [card_sdiff_of_subset hZsub,hW,hZ3] at hn
      change bareContacts G W x ≤ 4 - 3 at hn
      obtain ⟨h2,hEq,hCap⟩ := hRest x hxW
      change bareContacts G (H.filter (Bare G p)) x ≤ 2 at h2
      change bareContacts G H x = bareContacts G (H.filter (Bare G p)) x + bareContacts G W x at hEq
      have hxH := (mem_sdiff.mp (mem_sdiff.mp hxW).1).1
      obtain ⟨hCut,hRow⟩ := ManyHigh.bare_row_cut (G := G) (H := H) x
      rw [hRow] at hCut
      change bareContacts G H x + spokes G H x = bareDegree G x at hCut
      by_contra! h
      have h10 : bareDegree G x = 10 := by omega
      have hs := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha hxH h10
      omega
    have hh := sum_le_sum (s := Z) (g := fun _ => 9) hZsmall
    rw [sum_const,smul_eq_mul,hZ3] at hh
    omega
  have hZ2 : Z.card = 2 := by omega
  refine ⟨hZ2,hk1,?_,?_⟩
  · intro x hx
    have hX := hGrade x hx
    have hRestZ := sum_le_sum (s := Z.erase x) (g := fun _ => 10)
      (fun y hy => hGrade y (mem_erase.mp hy).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hx,hZ2] at hRestZ
    have hAdd := sum_erase_add (f := bareDegree G) Z hx
    omega
  · omega

#print axioms rank_eleven_one_eight_four_spoke_local_rows
end Erdos151.Order67
