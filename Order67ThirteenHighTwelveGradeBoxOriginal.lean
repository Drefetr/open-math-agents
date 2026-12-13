import Order67ThirteenHighTwelveGradeBox
import Order67ThirteenHighTwelveRootedLeafOriginal
import Order67ThirteenHighTwelveGradeElevenTrace

/-! Consume a checked rooted grade box using the same labels and genuine probe windows in the original graph. -/
namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open RankTenJoint (selectedLabels)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem original_grade_trace_valid {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {k m : Nat} {e : Fin 13 ↪ Fin 67} (ctx : ManyHigh.Context G H) (hH : H.card=13)
    (ha : G.indepNum=12) (hHigh : ∀ z ∈ H, 5≤bareDegree G z) (hImg : univ.map e=H)
    (hAdj : ∀ i j : Fin 13, (row (gradeRootRows k m) i).testBit j=true ↔ Bare G (e i) (e j))
    (hM : 3584=setWord (selectedLabels e (H.filter fun z => spokes G H z=8))) :
    ValidGradeTrace k m (fun i => bareDegree G (e i)) := by
  let F : SimpleGraph (Fin 13) :=
    { Adj := fun i j => Bare G (e i) (e j)
      symm := ⟨fun _ _ => RankTwelveCrossing.flipBare⟩
      loopless := ⟨fun _ hh => hh.1.ne rfl⟩ }
  let M := selectedLabels e (H.filter fun z => spokes G H z=8)
  have hBare (i j : Fin 13) : F.Adj i j ↔ Bare G (e i) (e j) := Iff.rfl
  have rows : RowsFor (fun i => row (gradeRootRows k m) i) F := hAdj
  intro c hc trace
  exact positive_caps_after_sound (M := M) rows
    (fun ca x b hp => positive_fast_of_word 3584 x b (hM.symm ▸ hp))
    (fun ca hcap => positive_bare_window_of_original ctx hH ha hHigh hImg hBare hcap) trace c hc

theorem original_rooted_grade_box_has_profile {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {k m : Nat} {e : Fin 13 ↪ Fin 67} {lo cap : Array Nat} (ctx : ManyHigh.Context G H) (hH : H.card=13)
    (ha : G.indepNum=12) (hHigh : ∀ z ∈ H, 5≤bareDegree G z) (hImg : univ.map e=H)
    (hAdj : ∀ i j : Fin 13, (row (gradeRootRows k m) i).testBit j=true ↔ Bare G (e i) (e j))
    (h3 : (H.filter fun z => spokes G H z=8).card=3)
    (hM : 3584=setWord (selectedLabels e (H.filter fun z => spokes G H z=8)))
    (hBox : GradeBoxCovered k m lo cap) (hBounds : ∀ i : Fin 13,
      row lo i≤bareDegree G (e i) ∧ bareDegree G (e i)≤row cap i)
    (hLabels : ∀ j : Fin 142, ValidRootedLeaf (gradeLeafAt j)) :
    ∃ j : Fin 142, (gradeLeafAt j).core=k ∧ (gradeLeafAt j).pivot=m ∧ Realizes G H (gradeLeafAt j).target := by
  obtain ⟨j,hk,hm,hb⟩ := hBox _ (original_grade_trace_valid ctx hH ha hHigh hImg hAdj hM) hBounds
  refine ⟨j,hk,hm,checked_rooted_leaf_realizes_supplied_profile (hLabels j) h3 hImg ?_ hb⟩
  simpa only [RootedLeaf.word,hk,hm,gradeRootRows] using hAdj

#print axioms original_grade_trace_valid
#print axioms original_rooted_grade_box_has_profile
end Erdos151.Order67.RankTwelveProfile
