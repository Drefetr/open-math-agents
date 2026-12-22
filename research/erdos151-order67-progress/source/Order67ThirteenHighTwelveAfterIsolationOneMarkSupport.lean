import Order67ThirteenHighTwelveAfterIsolationTenSix

/-! The one-mark case reduces to five unmarked high anchors around each (10,6) high. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)
open scoped Classical

theorem one_mark_ten_six_support
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {x : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hIso : ∀ u ∈ H, spokes G H u = 8 → bareContacts G H u = 0)
    (hCount : (H.filter fun u => spokes G H u = 8).card = 1)
    (hGrade : ∀ u ∈ H, bareDegree G u ≤ 9 + (7 - spokes G H u))
    (hTight : ∀ u ∈ H, spokes G H u ≠ 8 → bareDegree G u = 9 + (7 - spokes G H u) →
      spokes G H u = 6 ∨ spokes G H u = 7)
    (hxH : x ∈ H) (hx10 : bareDegree G x = 10) (hx6 : spokes G H x = 6) :
    let X := H \ H.filter (fun u => spokes G H u = 8)
    ∃ T : Finset (Fin 67), T ⊆ X ∧ G.IsIndepSet T ∧ x ∉ T ∧ T.card = 5 ∧
      bareRow G x ∩ H ⊆ T ∧
      (∀ y ∈ (X \ T).erase x, bareContacts G T y = 2) ∧
      (∀ y ∈ T, (bareDegree G y = 10 ∧ spokes G H y = 6) ∨ (bareDegree G y = 9 ∧ spokes G H y = 7)) ∧
      (T.filter (fun y => bareDegree G y = 10)).card = 3 ∧
      (T.filter (fun y => bareDegree G y = 9)).card = 2 := by
  intro X
  obtain ⟨e,hxJ,hM,hKeep,_,_,hCols,_,hTypes,hDef,hCases⟩ :=
    ten_six_endpoint ctx hH hAlpha hIso hCount.ge hGrade hTight hxH hx10 hx6
  let S := e.J ∩ H
  let T := S \ e.marks
  have hm1 : e.marks.card = 1 := hCount
  have he11 : e.J.card = 11 ∧ e.width = 6 ∧ e.deficit = 3 := by rcases hCases with h | h <;> omega
  have hMS : e.marks ⊆ S := fun u hu => mem_inter.mpr ⟨hM hu,(mem_filter.mp hu).1⟩
  have h5 : T.card = 5 := by
    change (S \ e.marks).card = 5
    rw [card_sdiff_of_subset hMS,show S.card = 6 from he11.2.1,hm1]
  have hSub : T ⊆ X := fun _ hu => mem_sdiff.mpr ⟨(mem_inter.mp (mem_sdiff.mp hu).1).2,(mem_sdiff.mp hu).2⟩
  have hTJ : T ⊆ e.J := fun _ hu => (mem_inter.mp (mem_sdiff.mp hu).1).1
  have hOld : bareRow G x ∩ H ⊆ T := by
    intro u hu
    obtain ⟨huA,huH⟩ := mem_inter.mp hu
    refine mem_sdiff.mpr ⟨mem_inter.mpr ⟨hKeep hu,huH⟩,fun huM => ?_⟩
    have hu8 := (mem_filter.mp huM).2
    have hp : 0 < bareContacts G H u := card_pos.mpr
      ⟨x,mem_filter.mpr ⟨hxH,RankTwelveCrossing.flipBare (mem_filter.mp huA).2⟩⟩
    rw [hIso u huH hu8] at hp
    exact (Nat.lt_irrefl 0) hp
  have hCol (y : Fin 67) (hy : y ∈ (X \ T).erase x) : bareContacts G T y = 2 := by
    obtain ⟨hyNe,hyO⟩ := mem_erase.mp hy
    obtain ⟨hyX,hyT⟩ := mem_sdiff.mp hyO
    obtain ⟨hyH,hyU⟩ := mem_sdiff.mp hyX
    have hyJ : y ∉ e.J := fun h => hyT (mem_sdiff.mpr ⟨mem_inter.mpr ⟨h,hyH⟩,hyU⟩)
    have hc := hCols y (mem_erase.mpr ⟨hyNe,mem_sdiff.mpr ⟨hyH,hyJ⟩⟩)
    have hFilter : T.filter (Bare G y) = S.filter (Bare G y) := by
      apply Subset.antisymm (filter_subset_filter _ sdiff_subset) _
      intro u hu
      obtain ⟨huS,hyu⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨huS,fun huM => ?_⟩,hyu⟩
      obtain ⟨huH,hu8⟩ := mem_filter.mp huM
      have hp : 0 < bareContacts G H u := card_pos.mpr ⟨y,mem_filter.mpr ⟨hyH,RankTwelveCrossing.flipBare hyu⟩⟩
      rw [hIso u huH hu8] at hp
      exact (Nat.lt_irrefl 0) hp
    change (T.filter (Bare G y)).card = 2
    rw [hFilter]
    exact hc
  have hA : T.filter (fun y => bareDegree G y = 10) = S.filter (fun y => spokes G H y = 6) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyT,hy10⟩ := mem_filter.mp hy
      have hyS := (mem_sdiff.mp hyT).1
      rcases hTypes y hyT with h | h
      · exact mem_filter.mpr ⟨hyS,h.2⟩
      · omega
    · intro hy
      obtain ⟨hyS,hy6⟩ := mem_filter.mp hy
      have hyM : y ∉ e.marks := fun h => by have := (mem_filter.mp h).2; omega
      have hyT : y ∈ T := mem_sdiff.mpr ⟨hyS,hyM⟩
      rcases hTypes y hyT with h | h
      · exact mem_filter.mpr ⟨hyT,h.1⟩
      · omega
  have hA3 : (T.filter (fun y => bareDegree G y = 10)).card = 3 := by
    rw [hA,← hDef,he11.2.2]
  have hB : T.filter (fun y => bareDegree G y = 9) = T \ T.filter (fun y => bareDegree G y = 10) := by
    ext y
    constructor
    · intro hy
      obtain ⟨hyT,hy9⟩ := mem_filter.mp hy
      exact mem_sdiff.mpr ⟨hyT,fun h => by have := (mem_filter.mp h).2; omega⟩
    · intro hy
      obtain ⟨hyT,hyA⟩ := mem_sdiff.mp hy
      rcases hTypes y hyT with h | h
      · exact (hyA (mem_filter.mpr ⟨hyT,h.1⟩)).elim
      · exact mem_filter.mpr ⟨hyT,h.1⟩
  have hB2 : (T.filter (fun y => bareDegree G y = 9)).card = 2 := by
    rw [hB,card_sdiff_of_subset (filter_subset _ _),h5,hA3]
  exact ⟨T,hSub,e.independent.mono (coe_subset.mpr hTJ),fun h => hxJ (hTJ h),h5,hOld,hCol,hTypes,hA3,hB2⟩

#print axioms one_mark_ten_six_support
end Erdos151.Order67.AfterIsolation
