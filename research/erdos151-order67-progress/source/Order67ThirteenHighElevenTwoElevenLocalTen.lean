import Order67ThirteenHighElevenTwoElevenCoexistence
import Order67ThirteenHighElevenIsolatedRawDeficit

/-! The only possible local ten retaining the grade-eleven high and its second class. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes effective)

open Classical in
theorem rank_eleven_two_eights_grade_eleven_local_ten_rows
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {p s : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hTwo : (isolates G H).card = 2)
    (hp : p ∈ H) (hp11 : bareDegree G p = 11)
    (hs : s ∈ H) (hs7 : spokes G H s = 7)
    (hJ : G.IsIndepSet J) (hLoc : OrdinaryLocal G J) (hn : J.card = 10)
    (ht : (J ∩ H).card ≤ 4) (hpJ : p ∈ J)
    (hr : 6 ≤ bareContacts G (J \ H) s) (hrAll : 8 ≤ bareContacts G J s) :
    let U := isolates G H
    let W := (H \ insert p U) \ H.filter (Bare G p)
    spokes G H p = 3 ∧ W ⊆ J ∧
      ∀ w ∈ W, bareDegree G w = 10 ∧ spokes G H w = 6 := by
  intro U W
  let S := J ∩ H
  let V := J ∩ U
  let R := S \ U
  let d := fun x : Fin 67 => 7 - spokes G H x
  let δ := sevenDeficit G H J
  let B := ∑ x ∈ J, bareDegree G x
  have hsU : s ∉ U := fun h => by have := (mem_filter.mp h).2; omega
  have hsJ := TwelveHighUpper.omitted_of_positive_low_contacts hJ (by omega : 0 < bareContacts G (J \ H) s)
  have hIso := rank_eleven_two_eights_high_isolation c hH hAlpha hTwo
  have hf : 63 ≤ effective G J := effective_floor_at_local_ten c.fourFree c.no14 hJ hLoc hn
  have hK : V.card ≤ 2 := (card_le_card inter_subset_right).trans_eq hTwo
  obtain ⟨hpU,_,_,hW,_,_⟩ := rank_eleven_two_eights_grade_eleven_high_split c hH hAlpha hTwo hp hp11
  change W.card + 1 = spokes G H p at hW
  obtain ⟨hRW,hCo⟩ := rank_eleven_two_eights_grade_eleven_coexistence c hH hAlpha hTwo hp hp11 hJ hpJ
  change R ⊆ insert p W at hRW
  change S.card ≤ spokes G H p + V.card at hCo
  change S.card ≤ 4 at ht
  have hMark := rank_eleven_isolated_marked_budget c hH hIso hJ (mem_sdiff.mpr ⟨hs,hsJ⟩)
  change effective G J + bareContacts G (J \ H) s + δ + 2 * U.card ≤
    5 * J.card + 26 + 3 * V.card + (if s ∈ U then 2 else 0) at hMark
  rw [show U.card = 2 from hTwo,if_neg hsU] at hMark
  have hEx := single_le_sum (s := univ \ J) (f := fun x => bareContacts G J x - 2)
    (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨mem_univ s,hsJ⟩)
  have hRaw := bareDegree_sum_eq_effective_add_excess hJ
  change B = effective G J + _ at hRaw
  have hB69 : 69 ≤ B := by omega
  have hLo := sum_le_sum (s := J \ H) (g := fun _ => 5) (fun x hx => c.lowGrade x (mem_sdiff.mp hx).2)
  rw [sum_const,smul_eq_mul] at hLo
  have hPart := sum_sdiff (f := bareDegree G) (inter_subset_left : J ∩ H ⊆ J)
  rw [sdiff_inter_self_left] at hPart
  change (∑ x ∈ J \ H, bareDegree G x) + (∑ x ∈ S, bareDegree G x) = B at hPart
  have hCards := card_sdiff_add_card_inter J H
  change (J \ H).card + S.card = J.card at hCards
  have hSU : S ∩ U = V := by
    ext x
    simp only [S,V,mem_inter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,isolates_subset h.2⟩,h.2⟩⟩
  have hRC := card_sdiff_add_card_inter S U
  rw [hSU] at hRC
  change R.card + V.card = S.card at hRC
  have hVS : V ⊆ S := hSU ▸ inter_subset_left
  have hCut (f : Fin 67 → ℕ) : (∑ x ∈ R, f x) + (∑ x ∈ V, f x) = ∑ x ∈ S, f x := by
    have hh := sum_sdiff (f := f) hVS
    have he : S \ V = R := by rw [←hSU]; ext x; simp [R]
    rwa [he] at hh
  have hVsum : (∑ x ∈ V, bareDegree G x) = V.card * 8 := by
    calc
      _ = ∑ _x ∈ V, (8 : ℕ) := sum_congr rfl fun x hx =>
        rank_eleven_isolated_high_grade_eight hIso (mem_inter.mp hx).2
      _ = _ := by rw [sum_const,smul_eq_mul]
  have hRcap := sum_le_sum (s := R) (g := fun _ => 11)
    (fun x _ => (bare_degree_le_independence_number G x).trans_eq hAlpha)
  rw [sum_const,smul_eq_mul] at hRcap
  have hHiCut := hCut (bareDegree G)
  have hpSp := (rank_eleven_two_eights_grade_eleven_spokes c hH hAlpha hTwo hp hp11).2
  have hS4 : S.card = 4 := by omega
  have hV1 : V.card = 1 := by omega
  have hp3 : spokes G H p = 3 := by omega
  have hδ6 : δ ≤ 6 := by omega
  have hW2 : W.card = 2 := by omega
  have hpW : p ∉ W := fun h => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_insert_self _ _)
  have hReq : R = insert p W :=
    eq_of_subset_of_card_le hRW (by rw [card_insert_of_notMem hpW,hW2]; omega)
  have hWS : W ⊆ S := by
    intro x hx
    have h : x ∈ R := hReq.symm ▸ mem_insert_of_mem hx
    exact (mem_sdiff.mp h).1
  have hpS : p ∈ S := mem_inter.mpr ⟨hpJ,hp⟩
  have hDS := sum_le_sum_of_subset_of_nonneg (f := d) (sdiff_subset : R ⊆ S)
    (fun _ _ _ => Nat.zero_le _)
  change (∑ x ∈ R, d x) ≤ _ at hDS
  rw [hReq,sum_insert hpW] at hDS
  have hp4 : d p = 4 := by simp [d,hp3]
  change d p + (∑ x ∈ W, d x) ≤ δ at hDS
  have hDW : (∑ x ∈ W, d x) ≤ 2 := by omega
  have hWCap (w : Fin 67) (hw : w ∈ W) : bareDegree G w ≤ 10 := by
    have hg := (bare_degree_le_independence_number G w).trans_eq hAlpha
    have hSingle := single_le_sum (s := W) (f := d) (fun _ _ => Nat.zero_le _) hw
    by_contra! h
    have h11 : bareDegree G w = 11 := by omega
    have hsp := (rank_eleven_two_eights_grade_eleven_spokes c hH hAlpha hTwo (mem_inter.mp (hWS hw)).2 h11).2
    change 7 - spokes G H w ≤ _ at hSingle
    omega
  have hWsum : 20 ≤ ∑ x ∈ W, bareDegree G x := by
    rw [hReq,sum_insert hpW,hp11,hVsum,hV1] at hHiCut
    omega
  have hW10 (w : Fin 67) (hw : w ∈ W) : bareDegree G w = 10 := by
    have hcap := hWCap w hw
    have hLo := sum_le_sum (s := W.erase w) (g := fun _ => 10)
      (fun v hv => hWCap v (mem_erase.mp hv).2)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hw,hW2] at hLo
    have hAdd := sum_erase_add W (bareDegree G) hw
    omega
  refine ⟨hp3,fun w hw => (mem_inter.mp (hWS hw)).1,?_⟩
  intro w hw
  have hw10 := hW10 w hw
  have hsp := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha (mem_inter.mp (hWS hw)).2 hw10
  have hDo := sum_le_sum (s := W.erase w) (f := fun _ => 1) (g := d) (fun v hv => by
    have hvW := (mem_erase.mp hv).2
    have hh := thirteen_high_eleven_grade_ten_spokes_le_six c hH hAlpha (mem_inter.mp (hWS hvW)).2 (hW10 v hvW)
    change 1 ≤ 7 - spokes G H v
    omega)
  rw [sum_const,smul_eq_mul,card_erase_of_mem hw,hW2,mul_one] at hDo
  have hAdd := sum_erase_add W d hw
  have hwD : d w ≤ 1 := by omega
  change 7 - spokes G H w ≤ 1 at hwD
  exact ⟨hw10,by omega⟩

#print axioms rank_eleven_two_eights_grade_eleven_local_ten_rows
end Erdos151.Order67
