import Order67ThirteenHighTwelvePositiveMaximumWidth

/-! Equality at width six and a grade-nine ceiling in a maximum independent twelve. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (effective spokes)
open scoped Classical

theorem positive_grade_nine_width_six {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hCap : ∀ j ∈ H, bareDegree G j ≤ 9)
    (hi : G.IsIndepSet I) (hn : I.card = 12) (hw : (I ∩ H).card = 6)
    (hm : 1 ≤ (H.filter (fun j => spokes G H j = 8)).card) :
    let M := H.filter fun j => spokes G H j = 8
    M.card = 1 ∧ Disjoint I M ∧
      (∀ y ∈ I ∩ H, bareDegree G y = 9 ∧ spokes G H y = 7) ∧
      (∀ l ∈ I \ H, bareDegree G l = 5) ∧
      ∀ j ∉ I, bareContacts G I j ≤ 2 := by
  intro M
  let S := I ∩ H
  let L := I \ H
  let e : Endpoint G H I := ⟨I,0,hi,ordinary_local_of_maximum_independent hi (hn.trans ha.symm),.refl I⟩
  have hSc : S.card = 6 := hw
  have hLc : L.card = 6 := by have := card_sdiff_add_card_inter I H; change L.card+S.card = I.card at this; omega
  have hMax := e.floor_le ctx
  have hf : e.floor = 84 := by simp [Endpoint.floor,e,hn]
  change e.floor ≤ effective G I at hMax
  let f := bareDegree G
  have hGradeS (j : Fin 67) (hj : j ∈ S) : f j ≤ 9 := hCap j (mem_inter.mp hj).2
  have hGradeL (j : Fin 67) (hj : j ∈ L) : f j ≤ 5 := ctx.lowGrade j (mem_sdiff.mp hj).2
  have hS := sum_le_sum hGradeS
  have hL := sum_le_sum hGradeL
  have hPart := sum_sdiff (f := f) (inter_subset_left : S ⊆ I)
  have hDiff : I \ S = L := by ext j; simp [S,L]
  rw [hDiff] at hPart
  change (∑ j ∈ L, f j) + (∑ j ∈ S, f j) = ∑ j ∈ I, f j at hPart
  have hRaw := bareDegree_sum_eq_effective_add_excess hi
  change (∑ j ∈ I,f j) = effective G I + ∑ j ∈ univ \ I,(bareContacts G I j-2) at hRaw
  have hS9 := (sum_eq_sum_iff_of_le hGradeS).mp (by
    simp only [sum_const,smul_eq_mul,hSc,hLc] at hS hL ⊢
    omega)
  have hL5 := (sum_eq_sum_iff_of_le hGradeL).mp (by
    simp only [sum_const,smul_eq_mul,hSc,hLc] at hS hL ⊢
    omega)
  have hDis : Disjoint I M := disjoint_left.mpr (by
    intro j hjI hjM
    obtain ⟨hjH,h8⟩ := mem_filter.mp hjM
    have hh : bareDegree G j = 9 := hS9 j (mem_inter.mpr ⟨hjI,hjH⟩)
    have := marked_grade h j hjH h8
    omega)
  have hK : e.markCount = 0 := by
    change (I ∩ M).card = 0
    rw [disjoint_iff_inter_eq_empty.mp hDis,card_empty]
  have hIso (z : Fin 67) (hz : z ∈ H) (hc : spokes G H z = 8) : bareContacts G H z = 0 :=
    card_eq_zero.mpr (eq_empty_iff_forall_notMem.mpr (fun y hy =>
      (h.1 z hz hc).1 y (mem_filter.mp hy).1 (mem_filter.mp hy).2.1))
  have hPay := e.isolated_budget_all ctx hH hIso
  change e.floor+2*M.card+e.deficit+e.lowExcess ≤ 5*I.card+26+3*e.markCount at hPay
  change 1 ≤ M.card at hm
  refine ⟨by omega,hDis,?_,hL5,?_⟩
  · intro j hj
    have hD := single_le_sum (s := S) (f := fun z => 7-spokes G H z) (fun _ _ => Nat.zero_le _) hj
    change 7-spokes G H j ≤ e.deficit at hD
    have hjH := (mem_inter.mp hj).2
    have h8 := ctx.spokesCap j hjH
    have hNe : spokes G H j ≠ 8 := fun he => disjoint_left.mp hDis (mem_inter.mp hj).1 (mem_filter.mpr ⟨hjH,he⟩)
    exact ⟨hS9 j hj,by omega⟩
  · intro j hj
    have hE := single_le_sum (s := univ \ I) (f := fun z => bareContacts G I z-2)
      (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ j,hj⟩)
    simp only [sum_const,smul_eq_mul,hSc,hLc] at hS hL
    omega

theorem rank_twelve_original_two_marks_grade_nine_maximum_width {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    2 ≤ (H.filter (fun j => spokes G H j = 8)).card → (∀ j ∈ H, bareDegree G j ≤ 9) →
      ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 12 → 7 ≤ (I ∩ H).card := by
  intro H hm hCap I hi h12
  have hLow (z : Fin 67) (hz : z ∉ H) : bareDegree G z ≤ 5 := by
    by_contra! hh
    exact hz (mem_filter.mpr ⟨mem_univ _,hh⟩)
  have hH : H.card = 13 := hc
  have ctx : ManyHigh.Context G H := ⟨hG,hn,by omega,hLow,fun y _ => bare_low_spokes_le_eight hG hn hLow y⟩
  have hm1 := (by decide : 1 ≤ 2).trans hm
  have h := original_graph_after_isolation hG hc hn ha hm1
  have h6 := (positive_maximum_width_and_marks ctx hH ha h hi h12).2.2.1
  by_contra! hSmall
  have hw : (I ∩ H).card = 6 := by omega
  have hmEq := (positive_grade_nine_width_six ctx hH ha h hCap hi h12 hw hm1).1
  omega

#print axioms positive_grade_nine_width_six
#print axioms rank_twelve_original_two_marks_grade_nine_maximum_width
end Erdos151.Order67.AfterIsolation
