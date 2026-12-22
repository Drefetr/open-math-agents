import Order67ThirteenHighElevenWordOriginal
import Order67ThirteenHighElevenLowWord101Coverage
import Order67ThirteenHighElevenLowWord101Distinct

/-! The signed 379-to-378 certificate on the original labelled bare graph. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset SimpleGraph RankTwelveWord
open RankTenJoint (selectedLabels)
open RankTwelveSupport (RowsFor setWord)
open scoped Classical

theorem rank_eleven_original_all_nine_graph101_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (∀ z ∈ H, bareDegree G z = 9) → ∀ e : Fin 13 ↪ Fin 67, univ.map e = H →
    (∀ i j : Fin 13, (row graph101.graph i).testBit j.val = true ↔ Bare G (e i) (e j)) → False := by
  intro H h9 e hImg hEdges
  let F : SimpleGraph (Fin 13) := {
    Adj := fun i j => Bare G (e i) (e j)
    symm := ⟨fun _ _ h => ⟨h.1.symm,fun ⟨w,h₁,h₂⟩ => h.2 ⟨w,h₂,h₁⟩⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  let Y := H.filter (fun z => bareDegree G z = 9)
  have hY : Y = H := filter_eq_self.mpr h9
  have hU : selectedLabels e Y = univ := by
    ext j
    have hj : e j ∈ H := hImg ▸ mem_map.mpr ⟨j,mem_univ _,rfl⟩
    simp [selectedLabels,hY,hj]
  have hBits : graph101.nines = setWord (selectedLabels e Y) := by rw [hU]; decide +kernel
  obtain ⟨hL,hC,hW⟩ := graph101_scores
  apply original_strict_word_certificate_impossible (c := graph101) (F := F) hG hc hn ha
    (fun z hz => (h9 z hz).le) hImg (fun _ _ => Iff.rfl) hEdges hBits hW graph101_distinct_costs
    (fun _ hs => (graph101_all_masks hs).2) (fun _ hm => (graph101_all_masks hm).1)
  have hC' : 54*(graph101.cap : ℤ) = 378 := by exact_mod_cast hC
  omega

#print axioms rank_eleven_original_all_nine_graph101_impossible
end Erdos151.Order67.RankElevenLowWord
