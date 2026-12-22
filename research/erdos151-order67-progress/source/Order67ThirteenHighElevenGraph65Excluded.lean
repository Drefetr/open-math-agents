import Order67ThirteenHighElevenCertificate65N8184
import Order67ThirteenHighElevenCertificate65N8185
import Order67ThirteenHighElevenCertificate65N8186
import Order67ThirteenHighElevenCertificate65N8187
import Order67ThirteenHighElevenCertificate65N8188
import Order67ThirteenHighElevenCertificate65N8189
import Order67ThirteenHighElevenCertificate65N8190
import Order67ThirteenHighElevenCertificate65N8191
import Order67ThirteenHighElevenWordLabelledExclusion

/-! Shape 65, with arbitrary grades on the first three labels below the common ceiling. -/
namespace Erdos151.Order67.RankElevenLowWord
open Finset SimpleGraph RankTwelveWord
open scoped Classical

def graph65Profile : Bool → Bool → Bool → Certificate
  | false, false, false => profile65N8184
  | true, false, false => profile65N8185
  | false, true, false => profile65N8186
  | true, true, false => profile65N8187
  | false, false, true => profile65N8188
  | true, false, true => profile65N8189
  | false, true, true => profile65N8190
  | true, true, true => profile65N8191

private theorem graph65_profile_checked (a b c : Bool) : CheckedProfile (graph65Profile a b c) := by
  cases a <;> cases b <;> cases c <;> first
    | exact profile65N8184_checked
    | exact profile65N8185_checked
    | exact profile65N8186_checked
    | exact profile65N8187_checked
    | exact profile65N8188_checked
    | exact profile65N8189_checked
    | exact profile65N8190_checked
    | exact profile65N8191_checked

private theorem graph65_profile_fields : ∀ a b c : Bool,
    (graph65Profile a b c).graph = profile65N8184.graph ∧
    (∀ i : Fin 13, (graph65Profile a b c).nines.testBit i.val =
      (if i = 0 then a else if i = 1 then b else if i = 2 then c else true)) := by
  decide +kernel

theorem rank_eleven_original_graph65_mixed_impossible {G : SimpleGraph (Fin 67)}
    (hG : G.CliqueFree 4) (hc : highCount G = 13) (hn : ∀ T, Safe G T → T.card ≤ 13)
    (ha : G.indepNum = 11) :
    let H := (univ : Finset (Fin 67)).filter fun z => 6 ≤ bareDegree G z
    (∀ z ∈ H, bareDegree G z ≤ 9) → ∀ e : Fin 13 ↪ Fin 67, univ.map e = H →
    (∀ i j : Fin 13, (row profile65N8184.graph i).testBit j.val = true ↔ Bare G (e i) (e j)) →
    (∀ i : Fin 13, 3 ≤ i.val → bareDegree G (e i) = 9) → False := by
  classical
  intro H hCap e hImg hEdges hTail
  let isNine (i : Fin 13) : Bool := decide (bareDegree G (e i) = 9)
  let cert := graph65Profile (isNine 0) (isNine 1) (isNine 2)
  have hp : CheckedProfile cert := graph65_profile_checked _ _ _
  obtain ⟨hGraph,hWord⟩ := graph65_profile_fields (isNine 0) (isNine 1) (isNine 2)
  apply original_labelled_word_exclusion (c := cert) hG hc hn ha hp.nineBound hp.weights hp.distinct
    hp.masks hp.strict hCap e hImg (fun i j => by simpa only [cert,hGraph] using hEdges i j)
  intro i
  change (graph65Profile _ _ _).nines.testBit i.val = true ↔ _
  rw [hWord i]
  by_cases h0 : i = 0
  · subst i
    simp [isNine]
  by_cases h1 : i = 1
  · subst i
    simp [isNine]
  by_cases h2 : i = 2
  · subst i
    simp [isNine]
  have hi : 3 ≤ i.val := by omega
  simp [h0,h1,h2,hTail i hi]

#print axioms rank_eleven_original_graph65_mixed_impossible
end Erdos151.Order67.RankElevenLowWord
