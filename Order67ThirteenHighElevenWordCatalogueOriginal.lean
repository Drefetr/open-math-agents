import Order67ThirteenHighElevenWordCatalogue0
import Order67ThirteenHighElevenWordLabelledExclusion

/-! A finite bank of signed low-incidence certificates precludes its actual labelled profiles. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset SimpleGraph RankTwelveWord
open scoped Classical

def MatchesLabelledProfile (G : SimpleGraph (Fin 67)) (e : Fin 13 ↪ Fin 67) (c : Certificate) : Prop :=
  (∀ i j : Fin 13, (row c.graph i).testBit j.val = true ↔ Bare G (e i) (e j)) ∧
  (∀ i : Fin 13, c.nines.testBit i.val = true ↔ bareDegree G (e i) = 9)

theorem original_checked_catalogue_exclusion {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) {bank : List Certificate} (hCheck : ∀ c ∈ bank, CheckedProfile c) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (∀ z ∈ H, bareDegree G z ≤ 9) → ∀ e : Fin 13 ↪ Fin 67, univ.map e = H →
    ∀ c ∈ bank, ¬ MatchesLabelledProfile G e c := by
  intro H hCap e hImg c hc' hMatch
  have p := hCheck c hc'
  exact original_labelled_word_exclusion hG hc hn ha p.nineBound p.weights p.distinct p.masks p.strict
    hCap e hImg hMatch.1 hMatch.2

theorem rank_eleven_original_first_sixteen_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (∀ z ∈ H, bareDegree G z ≤ 9) → ∀ e : Fin 13 ↪ Fin 67, univ.map e = H →
    ∀ c ∈ profileCatalogue0, ¬ MatchesLabelledProfile G e c :=
  original_checked_catalogue_exclusion hG hc hn ha profileCatalogue0_checked

#print axioms original_checked_catalogue_exclusion
#print axioms rank_eleven_original_first_sixteen_impossible
end Erdos151.Order67.RankElevenLowWord
