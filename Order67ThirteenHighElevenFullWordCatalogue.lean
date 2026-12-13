import Order67ThirteenHighElevenWordCatalogue0
import Order67ThirteenHighElevenWordCatalogue1
import Order67ThirteenHighElevenWordCatalogue2
import Order67ThirteenHighElevenWordCatalogue3
import Order67ThirteenHighElevenWordCatalogue4
import Order67ThirteenHighElevenWordCatalogue5
import Order67ThirteenHighElevenWordCatalogue6
import Order67ThirteenHighElevenWordCatalogue7
import Order67ThirteenHighElevenWordCatalogueOriginal
import Order67ThirteenHighElevenLowWord43Excluded
import Order67ThirteenHighElevenLowWord101Excluded

/-! All 130 supplied rank-eleven profiles with their corrected graph-level payment inequalities. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset SimpleGraph
open scoped Classical

def suppliedProfiles : List Certificate :=
  [graph43,graph101] ++ profileCatalogue0 ++ profileCatalogue1 ++ profileCatalogue2 ++ profileCatalogue3 ++ profileCatalogue4 ++ profileCatalogue5 ++ profileCatalogue6 ++ profileCatalogue7

theorem suppliedProfiles_length : suppliedProfiles.length = 130 := by
  simp only [suppliedProfiles, List.length_append]
  rfl

private theorem graph43_checked : CheckedProfile graph43 := by
  obtain ⟨hL,hK,hB,hW⟩ := graph43_scores
  refine ⟨hB,hW,graph43_distinct_costs,(fun _ hs => graph43_all_masks hs),?_⟩
  rw [hL,hK]
  decide

private theorem graph101_checked : CheckedProfile graph101 := by
  obtain ⟨hL,hK,hW⟩ := graph101_scores
  refine ⟨by decide +kernel,hW,graph101_distinct_costs,fun _ hs => graph101_all_masks hs,?_⟩
  have hk : graph101.cap = 7 := by omega
  rw [hL,hk]
  decide

theorem suppliedProfiles_checked : ∀ c ∈ suppliedProfiles, CheckedProfile c := by
  intro c hc
  simp only [suppliedProfiles,List.mem_append,List.mem_cons,List.not_mem_nil,or_false,or_assoc] at hc
  rcases hc with rfl | rfl | hc | hc | hc | hc | hc | hc | hc | hc
  · exact graph43_checked
  · exact graph101_checked
  · exact profileCatalogue0_checked c hc
  · exact profileCatalogue1_checked c hc
  · exact profileCatalogue2_checked c hc
  · exact profileCatalogue3_checked c hc
  · exact profileCatalogue4_checked c hc
  · exact profileCatalogue5_checked c hc
  · exact profileCatalogue6_checked c hc
  · exact profileCatalogue7_checked c hc

theorem rank_eleven_original_supplied_profiles_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (∀ z ∈ H, bareDegree G z ≤ 9) → ∀ e : Fin 13 ↪ Fin 67, univ.map e = H →
    ∀ c ∈ suppliedProfiles, ¬ MatchesLabelledProfile G e c :=
  original_checked_catalogue_exclusion hG hc hn ha suppliedProfiles_checked

#print axioms suppliedProfiles_length
#print axioms suppliedProfiles_checked
#print axioms rank_eleven_original_supplied_profiles_impossible
end Erdos151.Order67.RankElevenLowWord
