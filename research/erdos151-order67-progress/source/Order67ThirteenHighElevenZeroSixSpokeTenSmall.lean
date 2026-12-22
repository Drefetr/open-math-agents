import Order67ThirteenHighElevenZeroSixSpokeTenCut
import Order67ThirteenHighElevenZeroSixSpokeLowBounds
import Order67ThirteenHighElevenZeroSixSpokeDeficientNeighbor

/-! A grade-ten hub with at most six low spokes throughout the high set has at least two itself. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow bare_row_cut)
open AtMostFiveHigh (ordinaryContacts)

open Classical in
theorem rank_eleven_six_spoke_ten_small_cut_budget
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hu10 : bareDegree G u = 10) (hn : spokes G H u ≤ 2) :
    let S := bareRow G u ∩ H
    let W := (H \ bareRow G u).erase u
    let d := ∑ x ∈ S, (6 - spokes G H x)
    let K := ∑ x ∈ S, bareContacts G W x
    2 * spokes G H u + 1 + d ≤ K ∧ 12 * S.card + 3 * K ≤ 104 + 7 * d ∧ d ≤ 3 := by
  let A := bareRow G u
  let S := A ∩ H
  let W := (H \ A).erase u
  let P := S.filter (PureAt G)
  let d := ∑ x ∈ S, (6 - spokes G H x)
  let l := ordinaryContacts G (lows H)
  let k := bareContacts G W
  have hA : G.IsIndepSet A := TwelveHighUpper.bare_row_independent u
  have huA : u ∉ A := fun h => (mem_filter.mp h).2.1.ne rfl
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change S.card + spokes G H u = bareDegree G u at hCut
  have hDelta := rank_eleven_six_spoke_ten_row_deficit c hH hAlpha hSp hu hu10
  change d ≤ 3 at hDelta
  have hBare := rank_eleven_six_spoke_ten_cut_bare_budget c hH hAlpha hSp hu hu10
  change 2 * spokes G H u + 1 + d ≤ ∑ w ∈ W, min (bareContacts G S w) 2 at hBare
  have hK := sum_le_sum (s := W) (fun w _ => min_le_left (bareContacts G S w) 2)
  rw [sum_bareContacts_comm] at hK
  change _ ≤ ∑ x ∈ S, k x at hK
  have hOrd := rank_eleven_six_spoke_ten_cut_ordinary_budget c hH hAlpha hSp hu hu10
  change 14 * S.card + P.card ≤ 52 + ∑ x ∈ S, l x at hOrd
  have hNoSafe : ¬ ∃ I : Finset (Fin 67), 14 ≤ I.card ∧ Safe G I :=
    fun ⟨I,hI,hSafe⟩ => by have := c.no14 I hSafe; omega
  have hRow (s : Fin 67) (hs : s ∈ S) :
      2 * l s + 3 * k s ≤ 16 + 7 * (6 - spokes G H s) + (if PureAt G s then 2 else 0) := by
    obtain ⟨hsA,hsH⟩ := mem_inter.mp hs
    have hus : Bare G u s := (mem_filter.mp hsA).2
    have hsu : Bare G s u := ⟨hus.1.symm,fun ⟨z,hzs,hzu⟩ => hus.2 ⟨z,hzu,hzs⟩⟩
    have hs9 : bareDegree G s ≤ 9 := by
      have hg := hGrade s hsH
      by_contra! hg9
      have h10 : bareDegree G s = 10 := by omega
      have hr := rank_eleven_six_spoke_ten_row_deficit c hH hAlpha hSp hsH h10
      have hm : u ∈ bareRow G s ∩ H := mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _,hsu⟩,hu⟩
      have hd := single_le_sum (f := fun x => 6 - spokes G H x) (fun _ _ => Nat.zero_le _) hm
      omega
    have he : H.filter (Bare G s) = insert u (W.filter (Bare G s)) := by
      ext x
      constructor
      · intro hx
        obtain ⟨hxH,hxs⟩ := mem_filter.mp hx
        by_cases hxu : x = u
        · exact mem_insert.mpr (Or.inl hxu)
        · have hxA : x ∉ A := fun h => hA hsA h hxs.1.ne hxs.1
          exact mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr ⟨hxu,mem_sdiff.mpr ⟨hxH,hxA⟩⟩,hxs⟩)
      · intro hx
        rcases mem_insert.mp hx with rfl | hx
        · exact mem_filter.mpr ⟨hu,hsu⟩
        · obtain ⟨hxW,hxs⟩ := mem_filter.mp hx
          exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_erase.mp hxW).2).1,hxs⟩
    have hCross : bareContacts G H s = k s + 1 := by
      change (H.filter (Bare G s)).card = (W.filter (Bare G s)).card + 1
      rw [he,card_insert_of_notMem (fun h => (mem_erase.mp (mem_filter.mp h).1).1 rfl)]
    obtain ⟨hb,hbHigh⟩ := bare_row_cut (G := G) (H := H) s
    rw [hbHigh,hCross] at hb
    have hAmbient := TenHighThirteen.ordinary_low_contacts_add_bare_degree_le (G := G) (H := H) s
    change l s + bareDegree G s ≤ spokes G H s + G.degree s at hAmbient
    have hg := degree_le_thirteen_of_no_safe_fourteen c.fourFree hNoSafe s
    have hsC := hSp s hsH
    by_cases hc5 : spokes G H s = 5
    · by_cases hSmall : k s ≤ 1
      · have h := rank_eleven_six_spoke_low_degree_bounds c hH hAlpha hSp hGrade hDef hsH
          (by omega) (by omega)
        change l s ≤ spokes G H s + 5 at h
        split <;> omega
      · have h := rank_eleven_six_spoke_low_degree_clique_bound c hH hAlpha hSp hGrade hDef hsH (by omega)
        change l s ≤ spokes G H s + 2 at h
        split <;> omega
    by_cases hc6 : spokes G H s = 6
    · rcases (show k s = 0 ∨ k s = 1 ∨ k s = 2 by omega) with h0 | h1 | h2
      · have h := rank_eleven_six_spoke_low_degree_clique_bound c hH hAlpha hSp hGrade hDef hsH (by omega)
        change l s ≤ spokes G H s + 2 at h
        split <;> omega
      · have hEdges (x : Fin 67) (hx : x ∉ H) (hxs : G.Adj s x) : Bare G s x :=
          rank_eleven_six_spoke_eight_six_low_edges_bare_near_deficient c hH hAlpha hSp hGrade hDef
            hsH hu (by omega) hsu (by omega) hc6 hx hxs
        have hL : l s ≤ 6 := by
          change ((lows H).filter (G.Adj s)).card ≤ 6
          rw [←hc6]
          exact card_le_card fun x hx => mem_filter.mpr
            ⟨(mem_filter.mp hx).1,hEdges x (mem_sdiff.mp (mem_filter.mp hx).1).2 (mem_filter.mp hx).2⟩
        split <;> omega
      · have hPure := rank_eleven_six_spoke_nine_six_pure c hH hAlpha hSp hDef hsH (by omega) hc6
        have hL : l s ≤ 6 := by
          change ((lows H).filter (G.Adj s)).card ≤ 6
          rw [←hc6]
          exact card_le_card fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,hPure x (mem_filter.mp hx).2⟩
        rw [if_pos hPure]
        omega
    split <;> omega
  have hSum := sum_le_sum hRow
  rw [sum_add_distrib,←mul_sum,←mul_sum,sum_add_distrib,sum_add_distrib,
    sum_const,smul_eq_mul,←mul_sum,←sum_filter,sum_const,smul_eq_mul] at hSum
  change 2 * (∑ x ∈ S, l x) + 3 * (∑ x ∈ S, k x) ≤ S.card * 16 + 7 * d + P.card * 2 at hSum
  have hUpper : 12 * S.card + 3 * (∑ x ∈ S, k x) ≤ 104 + 7 * d := by omega
  exact ⟨hBare.trans hK,hUpper,hDelta⟩

open Classical in
theorem rank_eleven_six_spoke_ten_has_two_low_spokes
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hu10 : bareDegree G u = 10) : 2 ≤ spokes G H u := by
  by_contra! hn
  obtain ⟨hLower,hUpper,hDeficit⟩ := rank_eleven_six_spoke_ten_small_cut_budget c hH hAlpha hSp hGrade hDef
    hu hu10 (by omega)
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  omega

open Classical in
theorem rank_eleven_six_spoke_ten_two_cut_profiles
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {u : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 10)
    (hDef : ∀ x ∈ H, bareDegree G x ≤ 9 + (6 - spokes G H x))
    (hu : u ∈ H) (hu10 : bareDegree G u = 10) (hu2 : spokes G H u = 2) :
    let S := bareRow G u ∩ H
    let W := (H \ bareRow G u).erase u
    let d := ∑ x ∈ S, (6 - spokes G H x)
    let K := ∑ x ∈ S, bareContacts G W x
    (K = 7 ∧ d = 2) ∨ (K = 8 ∧ d = 3) ∨ (K = 9 ∧ d = 3) := by
  intro S W d K
  obtain ⟨hLower,hUpper,hDeficit⟩ := rank_eleven_six_spoke_ten_small_cut_budget c hH hAlpha hSp hGrade hDef
    hu hu10 hu2.le
  change 2 * spokes G H u + 1 + d ≤ K at hLower
  change 12 * S.card + 3 * K ≤ 104 + 7 * d at hUpper
  change d ≤ 3 at hDeficit
  have hCut := (bare_row_cut (G := G) (H := H) u).1
  change S.card + spokes G H u = bareDegree G u at hCut
  omega

#print axioms rank_eleven_six_spoke_ten_small_cut_budget
#print axioms rank_eleven_six_spoke_ten_has_two_low_spokes
#print axioms rank_eleven_six_spoke_ten_two_cut_profiles
end Erdos151.Order67
