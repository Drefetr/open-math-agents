import Order67ThirteenHighTwelvePositiveActualRow
import Order67ThirteenHighTwelvePositiveWindows

/-! Keep the physical terminal and its low excess in the profile row, including probes with an extra low. -/
namespace Erdos151.Order67.RankTwelveSupport
open Finset SimpleGraph
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open RankTenJoint (selectedLabels)
open scoped Classical

def ProfileRow (F : SimpleGraph (Fin 13)) [DecidableRel F.Adj] (cap : Fin 13 → Nat)
    (i : Fin 13) (b extra : Nat) (S : Finset (Fin 13)) (n lowExcess : Nat) : Prop :=
  let u := n-(b+extra)
  let t := contacts F S i
  AtlasIndependentMask F S ∧ i ∉ S ∧ 9 ≤ n ∧ n ≤ 12 ∧ b+extra ≤ n ∧ S.card ≤ n ∧
    contacts F univ i ≤ t+u ∧ S.card ≤ t+2*u ∧
    floorAt n + (∑ j ∈ univ \ S, (contacts F S j - 2)) + (b-u-max 2 t) + lowExcess ≤
      5*n + ∑ j ∈ S, (cap j - 5)

noncomputable def retainedCharge (G : SimpleGraph (Fin 67)) (H J : Finset (Fin 67)) (x : Fin 67) : Nat :=
  ∑ j ∈ (H \ J).erase x, (bareContacts G (RankElevenLowIncidence.retained G H J x) j -
    (2-bareContacts G (J ∩ H) j))

theorem physical_probe_has_charged_profile_row {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hImg : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {cap : Fin 13 → Nat} (hCap : ∀ i, bareDegree G (e i) ≤ cap i)
    (i : Fin 13) {extra : Nat} (hSize : I.card=bareDegree G (e i)+extra) (h7 : 7 ≤ I.card)
    (hi : G.IsIndepSet I) (hN : ∀ z ∈ I, G.Adj (e i) z) (hB : bareRow G (e i) ⊆ I)
    (hCut : I ∩ H = bareRow G (e i) ∩ H) :
    ∃ z : Endpoint G H I,
      ProfileRow F cap i (bareDegree G (e i)) extra (selectedLabels e z.J) z.J.card
        (retainedCharge G H z.J (e i) + z.lowExcess) ∧
      bareDegree G (e i) - z.steps - contacts F (selectedLabels e z.J) i ≤
        (RankElevenLowIncidence.retained G H z.J (e i)).card := by
  have hiH : e i ∈ H := hImg ▸ mem_map.mpr ⟨i,mem_univ _,rfl⟩
  obtain ⟨z,hOut,hn,hFloor,hOld,hWide,hRet,hBudget⟩ := RankTwelveMask.actual_root_row ctx ha hiH h7 hi hN hB hCut
  let S := selectedLabels e z.J
  let x := e i
  let t := bareContacts G (z.J ∩ H) x
  let r := bareDegree G x - z.steps - t
  let A := H \ z.J
  let d (y : Fin 67) := bareContacts G (z.J ∩ H) y
  have hxA : x ∈ A := mem_sdiff.mpr ⟨hiH,hOut⟩
  have hEx := sum_erase_add A (fun j => d j-2) hxA
  change (∑ j ∈ A.erase x,(d j-2)) + (t-2) = RankTenJoint.bareHighExcess G H z.J at hEx
  have hRoom := RankTenJoint.grade_bonus_raw (I := z.J) ctx hHigh
  change z.raw ≤ 5*z.J.card + RankTenJoint.gradeBonus G H z.J at hRoom
  change z.floor + (t+r-2) + (∑ j ∈ A.erase x,(d j-2)) + retainedCharge G H z.J x + z.lowExcess ≤ z.raw at hBudget
  have ⟨hInd,hWidth⟩ := RankTenJoint.labeled_selected_shape hImg hAdj z.independent
  have hCo := projected_contacts (J := z.J) hImg hAdj i
  have ht : contacts F S i=t := hCo.1
  have hd := hCo.2
  have hE := RankTenJoint.labeled_bare_high_excess (J := z.J) hImg hAdj
  have hGain := (projected_costs (J := z.J) hImg hAdj hCap).1
  change RankTenJoint.gradeBonus G H z.J ≤ ∑ j ∈ S,(cap j-5) at hGain
  have hSpan : 9 ≤ z.J.card ∧ z.J.card ≤ 12 := by rcases hFloor with h|h|h|h <;> omega
  have hf : floorAt z.J.card=z.floor := rfl
  have hU : z.J.card-(bareDegree G (e i)+extra) = z.steps := by omega
  have hRow : (t-2) + (bareDegree G x-z.steps-max 2 t) = t+r-2 := by dsimp [r]; omega
  refine ⟨z,?_,?_⟩
  · change ProfileRow F cap i (bareDegree G x) extra S z.J.card (retainedCharge G H z.J x + z.lowExcess)
    unfold ProfileRow
    dsimp only
    change z.J.card-(bareDegree G x+extra)=z.steps at hU
    rw [hU,ht,hd]
    refine ⟨hInd,fun hv => hOut (mem_filter.mp hv).2,hSpan.1,hSpan.2,?_,?_,hOld,?_,?_⟩
    · dsimp [x]; omega
    · exact hWidth.le.trans (card_le_card inter_subset_left)
    · rw [hWidth]; exact hWide
    · change _ + (∑ j ∈ univ \ selectedLabels e z.J, (((selectedLabels e z.J).filter (F.Adj j)).card-2)) + _ + _ ≤ _
      rw [hE,hf]
      omega
  · change bareDegree G x-z.steps-contacts F S i ≤ _
    rwa [ht]

theorem physical_probe_has_profile_row {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hImg : univ.map e = H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {cap : Fin 13 → Nat} (hCap : ∀ i, bareDegree G (e i) ≤ cap i)
    (i : Fin 13) {extra : Nat} (hSize : I.card=bareDegree G (e i)+extra) (h7 : 7 ≤ I.card)
    (hi : G.IsIndepSet I) (hN : ∀ z ∈ I, G.Adj (e i) z) (hB : bareRow G (e i) ⊆ I)
    (hCut : I ∩ H = bareRow G (e i) ∩ H) :
    ∃ z : Endpoint G H I,
      ProfileRow F cap i (bareDegree G (e i)) extra (selectedLabels e z.J) z.J.card z.lowExcess ∧
      bareDegree G (e i) - z.steps - contacts F (selectedLabels e z.J) i ≤
        (RankElevenLowIncidence.retained G H z.J (e i)).card := by
  obtain ⟨z,hr,hRet⟩ := physical_probe_has_charged_profile_row ctx ha hHigh hImg hAdj hCap i hSize h7 hi hN hB hCut
  obtain ⟨a,b,c,d,f,g,j,k,budget⟩ := hr
  exact ⟨z,⟨a,b,c,d,f,g,j,k,by omega⟩,hRet⟩

#print axioms physical_probe_has_charged_profile_row
#print axioms physical_probe_has_profile_row
end Erdos151.Order67.RankTwelveSupport
