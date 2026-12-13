import Order67ThirteenHighTwelveThreeMarkDegreeTwoLeaves
import Order67ThirteenHighTwelveMarkedTwoLargeHighs

/-! Propagate grade nine through the two-regular part of the unmarked three-mark core. -/
namespace Erdos151.Order67.AfterIsolation

open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)
open scoped Classical

private theorem three_mark_grade_cap {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (h : Conclusion G H)
    (hDeg : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z ≤ 2)
    (z : Fin 67) (hz : z ∈ H) : bareDegree G z ≤ 9 := by
  by_cases hz8 : spokes G H z = 8
  · rw [marked_grade h z hz hz8]
    decide
  · have hc := hDeg z hz hz8
    have hs := ctx.spokesCap z hz
    have he := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) z
    omega

private theorem three_mark_selected_internal_grade_nine
    {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (h : Conclusion G H)
    (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    {y : Fin 67}
    (e : Endpoint G H I) (hyH : y ∈ H) (hyU : spokes G H y ≠ 8)
    (hyJ : y ∈ e.J) (hyContacts : bareContacts G H y = 2)
    (hDef : e.deficit = 0) : bareDegree G y = 9 := by
  have hyMem : y ∈ e.J ∩ H := mem_inter.mpr ⟨hyJ,hyH⟩
  have hyDef := single_le_sum (s := e.J ∩ H) (f := fun z => 7 - spokes G H z)
    (fun _ _ => Nat.zero_le _) hyMem
  change 7 - spokes G H y ≤ e.deficit at hyDef
  rw [hDef] at hyDef
  have hySp : spokes G H y ≤ 7 := by
    have ht := ctx.spokesCap y hyH
    omega
  have hySpEq : spokes G H y = 7 := by omega
  have hs := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) y
  have hd := hCap y hyH
  omega

/-- Every unmarked degree-two vertex in the ten-vertex core has grade nine. -/
theorem three_mark_internal_grade_nine
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hm : (H.filter (fun z => spokes G H z = 8)).card = 3)
    (hDeg : ∀ z ∈ H, spokes G H z ≠ 8 → bareContacts G H z ≤ 2)
    (hIrreg : ∃ z ∈ H \ (H.filter fun z => spokes G H z = 8), bareContacts G H z ≠ 2)
    {x : Fin 67} (hxH : x ∈ H) (hx9 : bareDegree G x = 9)
    {z : Fin 67} (hzH : z ∈ H) (hzUnmarked : spokes G H z ≠ 8)
    (hzTwo : bareContacts G H z = 2) : bareDegree G z = 9 := by
  let M := H.filter fun y => spokes G H y = 8
  let U := H \ M
  have hCap : ∀ y ∈ H, bareDegree G y ≤ 9 := three_mark_grade_cap ctx h hDeg
  have hx8 : spokes G H x ≠ 8 := by
    intro hx
    have := marked_grade h x hxH hx
    omega
  have hxSplit := ElevenHighThirteen.bare_grade_spoke_split (G := G) (H := H) x
  have hxSpCap := ctx.spokesCap x hxH
  have hxSp : spokes G H x = 7 := by
    have hc := hDeg x hxH hx8
    omega
  obtain ⟨hUpos,hUL,e,hxNotJ,hn,hw,hk,hr,hDef,hLow,
      hSelectedLeaves,hOmittedLeaves,hKeep,hCross⟩ :=
    three_mark_degree_two_root_leaves ctx hH ha h hm hDeg hIrreg hxH hx9
  have hzU : z ∈ U := mem_sdiff.mpr ⟨hzH,fun hzM => hzUnmarked (mem_filter.mp hzM).2⟩
  have hContactDrop (T : Finset (Fin 67)) (hT : T ⊆ H) (y : Fin 67) (hy : y ∈ H) :
      bareContacts G (T \ M) y = bareContacts G T y := by
    unfold bareContacts
    congr 1
    ext w
    simp only [mem_filter,mem_sdiff]
    constructor
    · rintro ⟨⟨hwT,_⟩,hwy⟩
      exact ⟨hwT,hwy⟩
    · rintro ⟨hwT,hwy⟩
      refine ⟨⟨hwT,? _⟩,hwy⟩
      intro hwM
      exact (h.1 w (hT hwT) (mem_filter.mp hwM).2).1 y hy hwy.1.symm
  have hzUContacts : bareContacts G U z = 2 := by
    rw [hContactDrop H Subset.rfl z hzH]
    exact hzTwo
  by_cases hzJ : z ∈ e.J
  · exact three_mark_selected_internal_grade_nine ctx h hCap e hzH hzUnmarked hzJ hzTwo hDef
  · let A := U.filter (Bare G z)
    let B := (e.J ∩ H).filter (Bare G z)
    have hAc : A.card = 2 := by
      change bareContacts G U z = 2 at hzUContacts
      simpa [A,bareContacts] using hzUContacts
    have hBc : B.card = 2 := by
      have hc := hCross z (mem_sdiff.mpr ⟨hzH,hzJ⟩)
      change bareContacts G (e.J ∩ H) z = bareContacts G H z at hc
      rw [hzTwo] at hc
      simpa [B,bareContacts] using hc
    have hBsub : B ⊆ A := by
      intro y hy
      obtain ⟨hyJH,hb⟩ := mem_filter.mp hy
      obtain ⟨hyJ,hyH⟩ := mem_inter.mp hyJH
      have hyMark : y ∉ M := by
        intro hyM
        have hy8 := (mem_filter.mp hyM).2
        exact (h.1 y hyH hy8).1 z hzH hb.1.symm
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hyH,hyMark⟩,hb⟩
    have hBA : B = A := eq_of_subset_of_card_le hBsub (by omega)
    have hBInternal : ∃ y ∈ B, bareContacts G H y = 2 := by
      by_contra hNo
      have hSub : B ⊆ (U ∩ e.J).filter (fun y => bareContacts G H y = 1) := by
        intro y hyB
        obtain ⟨hyJH,hb⟩ := mem_filter.mp hyB
        obtain ⟨hyJ,hyH⟩ := mem_inter.mp hyJH
        have hyU : y ∈ U := (mem_filter.mp (hBsub hyB)).1
        have hyOne : bareContacts G H y = 1 := by
          have hpos := hUpos y hyU
          have hle := hDeg y hyH (fun hy8 => (mem_sdiff.mp hyU).2 (mem_filter.mpr ⟨hyH,hy8⟩))
          have hne2 : bareContacts G H y ≠ 2 := by
            intro heq
            exact hNo ⟨y,hyB,heq⟩
          omega
        exact mem_filter.mpr ⟨mem_inter.mpr ⟨hyU,hyJ⟩,hyOne⟩
      have hCard := card_le_card hSub
      rw [hSelectedLeaves] at hCard
      omega
    obtain ⟨y,hyB,hyTwo⟩ := hBInternal
    have hyH : y ∈ H := (mem_inter.mp (mem_filter.mp hyB).1).2
    have hyJ : y ∈ e.J := (mem_inter.mp (mem_filter.mp hyB).1).1
    have hyU : y ∈ U := (mem_filter.mp (hBsub hyB)).1
    have hyUnmarked : spokes G H y ≠ 8 := fun hy8 => (mem_sdiff.mp hyU).2 (mem_filter.mpr ⟨hyH,hy8⟩)
    have hy9 := three_mark_selected_internal_grade_nine ctx h hCap e hyH hyUnmarked hyJ hyTwo hDef
    obtain ⟨hUposY,hULY,eY,hyNotJ,hnY,hwY,hkY,hrY,hDefY,hLowY,
      hSelLY,hOmitLY,hKeepY,hCrossY⟩ :=
      three_mark_degree_two_root_leaves ctx hH ha h hm hDeg hIrreg hyH hy9
    have hzy : Bare G y z := flipBare (mem_filter.mp (hBsub hyB)).2
    have hzRow : z ∈ bareRow G y := by simp [bareRow,hzy]
    have hzJY : z ∈ eY.J := hKeepY (mem_inter.mpr ⟨hzRow,hzH⟩)
    exact three_mark_selected_internal_grade_nine ctx h hCap eY hzH hzUnmarked hzJY hzTwo hDefY

/-- The propagation theorem on the original graph, with the high set fixed by grade six. -/
theorem rank_twelve_original_three_mark_internal_grade_nine
    {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13)
    (hn : ∀ T, Safe G T → T.card ≤ 13) (ha : G.indepNum = 12)
    (hm : (((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)).filter
      (fun z => spokes G ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) z = 8)).card = 3)
    (hDeg : ∀ z ∈ (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z),
      spokes G ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) z ≠ 8 →
        bareContacts G ((univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)) z ≤ 2) :
    let H := (univ : Finset (Fin 67)).filter (fun z => 6 ≤ bareDegree G z)
    ∀ z ∈ H \ (H.filter fun z => spokes G H z = 8), bareContacts G H z = 2 →
      bareDegree G z = 9 := by
  intro H z hzHhz hzTwo
  have hH : H.card = 13 := hc
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! hLarge
    exact hv (mem_filter.mpr ⟨mem_univ _,hLarge⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG,hn,by omega,hLow,fun v _ => bare_low_spokes_le_eight hG hn hLow v⟩
  have hPositive : 1 ≤ (H.filter fun y => spokes G H y = 8).card := by rw [hm]; decide
  have h : Conclusion G H := original_graph_after_isolation hG hc hn ha hPositive
  obtain ⟨x,hxH,y,hyH,hxy,hxyAdj,hxGrade,hyGrade⟩ :=
    original_positive_marks_independent_large_pair hG hc hn ha hPositive
  have hCap : ∀ w ∈ H, bareDegree G w ≤ 9 := three_mark_grade_cap ctx h hDeg
  have hx9 : bareDegree G x = 9 := by have := hCap x hxH; omega
  have hIrreg := rank_twelve_original_three_marks_not_two_regular hG hc hn ha hm
  have hzH : z ∈ H := (mem_sdiff.mp hzHhz).1
  have hzUnmarked : spokes G H z ≠ 8 := fun hz8 =>
    (mem_sdiff.mp hzHhz).2 (mem_filter.mpr ⟨hzH,hz8⟩)
  exact three_mark_internal_grade_nine ctx hH ha h hm hDeg hIrreg hxH hx9 hzH hzUnmarked hzTwo

#print axioms three_mark_internal_grade_nine
#print axioms rank_twelve_original_three_mark_internal_grade_nine
end Erdos151.Order67.AfterIsolation

