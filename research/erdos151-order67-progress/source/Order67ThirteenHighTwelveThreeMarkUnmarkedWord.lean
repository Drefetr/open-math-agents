import Order67ThirteenHighTwelveNineConeRows
import Order67ThirteenHighTwelveWideFloorOriginal
import Order67ThirteenHighTwelveThreeMarksSmallDegree

/-! Label all thirteen highs around any specified unmarked high. The three marks occupy
labels 9, 10 and 11 even when the specified root also has an empty row. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph RankTwelveWord
open ElevenHighThirteen (spokes)
open RankTenJoint (selectedLabels)
open scoped Classical

theorem three_marks_any_unmarked_nine_core_cut {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hH : H.card=13) (h : AfterIsolation.Conclusion G H)
    (hm : (H.filter fun z => spokes G H z=8).card=3)
    {x : Fin 67} (hxH : x ∈ H) (hOff : spokes G H x ≠ 8) :
    let M := H.filter fun z => spokes G H z=8
    ∃ (k : Fin 1897) (mask : Fin 512) (m : Fin 4 → Nat) (e : Fin 13 ↪ Fin 67),
      let F := indexedCut (by decide : 9+4=13) (atlasGraphAtNine k) m
      univ.map e = H ∧ e 12 = x ∧ 3584 = setWord (selectedLabels e M) ∧
      (∀ i j, F.Adj i j ↔ Bare G (e i) (e j)) ∧
      RowsFor (fun i => row (nineConeRows (nineCoreRows k) mask) i) F := by
  intro M
  let P := insert x M
  have hMH : M ⊆ H := filter_subset _ _
  have hxM : x ∉ M := fun hx => hOff (mem_filter.mp hx).2
  have hPH : P ⊆ H := insert_subset hxH hMH
  have hP4 : P.card = 4 := by
    change (insert x M).card=4
    rw [card_insert_of_notMem hxM]
    exact congrArg (·+1) hm
  have hIso (v : Fin 67) (hv : v ∈ M) := (h.1 v (hMH hv) (mem_filter.mp hv).2).1
  have hi : G.IsIndepSet P := by
    intro v hv w hw hne hvw
    rcases mem_insert.mp hv with rfl | hvM
    · rcases mem_insert.mp hw with he | hwM
      · exact hne he.symm
      · exact hIso w hwM _ hxH hvw.symm
    · exact hIso v hvM _ (hPH hw) hvw
  have h9 : (H \ P).card=9 := by rw [card_sdiff_of_subset hPH,hH,hP4]
  obtain ⟨k,o,ho,hB⟩ := HighCut.label_bare_cut h9 atlasGraphAtNine every_triangle_free_fin9_is_atlas_representative
  let hw : 9+4=13 := by decide
  have hPI : P ∩ H = P := inter_eq_left.mpr hPH
  have hWidth : (P ∩ H).card=4 := by rwa [hPI]
  have hSub : M ⊆ P ∩ H := fun _ hv => mem_inter.mpr ⟨mem_insert_of_mem hv,hMH hv⟩
  obtain ⟨m,e,_,hb,hImg,hAdj,hOut,hIn,_,hPre,hZero⟩ :=
    sorted_marked_incidence_cut hw hWidth hi hSub hIso ho hB
  have hPre3 (j : Fin 4) : e (insideLabel hw j) ∈ M ↔ j.val<3 := (hPre j).trans (by rw [hm])
  have hNot : e (insideLabel hw 3) ∉ M := fun ht => (by decide : ¬ (3 : Fin 4).val < 3) ((hPre3 3).mp ht)
  have hxRoot := (mem_insert.mp (mem_inter.mp (hIn 3)).1).resolve_right hNot
  have hWord : 3584 = setWord (selectedLabels e M) := by
    refine mark_word_from_cut_prefix (r := 9) (q := 3) hw (by decide) ?_ hPre3
    intro i hv
    have hoMem : o i ∈ H \ P := ho ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
    rw [hOut] at hv
    exact (mem_sdiff.mp hoMem).2 (mem_insert_of_mem hv)
  refine ⟨k,⟨m 3,hb 3⟩,m,e,hImg,hxRoot,hWord,hAdj,?_⟩
  apply cutWords_correct
  · exact nine_core_rows_correct k
  · intro j
    fin_cases j <;> first | exact (hZero _ (by rw [hm]; decide)).symm | rfl

#print axioms three_marks_any_unmarked_nine_core_cut
end Erdos151.Order67.RankTwelveSupport
