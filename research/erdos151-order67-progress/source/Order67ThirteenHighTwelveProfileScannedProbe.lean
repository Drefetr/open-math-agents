import Order67ThirteenHighTwelveProfileLowPurity

namespace Erdos151.Order67.RankTwelveProfile
open Finset SimpleGraph RankTwelveWord RankTwelveSupport
open RankTenJoint (selectedLabels)
open ManyHigh (bareRow)
open LocalEndpoint (Endpoint)
open scoped Classical

theorem selected_highs_of_drop_scan {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    {F : SimpleGraph (Fin 13)} [DecidableRel F.Adj] {e : Fin 13 ↪ Fin 67}
    (ctx : ManyHigh.Context G H) (ha : G.indepNum ≤ 12) (hHigh : ∀ x ∈ H, 5 ≤ bareDegree G x)
    (hImg : univ.map e=H) (hAdj : ∀ i j, F.Adj i j ↔ Bare G (e i) (e j))
    {p : Profile} {cols : List (Nat × Nat)} (hScan : DropInterval p cols 0 8192)
    (hRows : RowsFor (fun j => row p.rows j) F) (hCap : ∀ i, bareDegree G (e i) ≤ p.b i)
    (i : Fin 13) (hb : bareDegree G (e i)=p.b i) (h7 : 7 ≤ p.b i) :
    ∃ z : Endpoint G H (bareRow G (e i)),
      let s := setWord (selectedLabels e z.J)
      e i ∉ z.J ∧
      (i.val=0 → (z.J ∩ H).card=6 ∧ 5 ≤ (RankElevenLowIncidence.retained G H z.J (e i)).card ∧
        s &&& 7 ≠ 0 ∧ z.lowExcess=0) ∧
      (∀ c ∈ cols, i.val=c.1 → s &&& c.2=c.2 ∧ z.lowExcess=0) := by
  let I := bareRow G (e i)
  have hc : I.card=bareDegree G (e i) := TwelveHighUpper.bare_row_card (e i)
  obtain ⟨z,hr,hRet⟩ := physical_probe_has_profile_row (extra := 0) ctx ha hHigh hImg hAdj hCap i
    hc (by omega) (TwelveHighUpper.bare_row_independent _) (fun y hy => (mem_filter.mp hy).2.1) Subset.rfl rfl
  let S := selectedLabels e z.J
  let s := setWord S
  have hw := raw_profile_word_of_row hRows hr
  rw [hb] at hw
  change rawProfileRow p s i (p.b i) 0 z.J.card z.lowExcess=true at hw
  unfold rawProfileRow at hw
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hw
  obtain ⟨⟨⟨ho,hInd⟩,h9,h12⟩,hw⟩ := hw
  have hs : s < 8192 := encodeRow_lt _
  have hd := (drop_scan_at_budget i (hScan s (Nat.zero_le _) hs) hInd ho h9 h12).2
    (raw_row_weaken_excess (Nat.zero_le _) hw)
  have hZero (h1 : rawRowAt p s i (p.b i) 0 z.J.card 1=false) : z.lowExcess=0 := by
    by_contra! hp
    have hh := raw_row_weaken_excess (by omega : 1 ≤ z.lowExcess) hw
    rw [h1] at hh
    contradiction
  have hO : e i ∉ z.J := fun hy => hr.2.1 (mem_filter.mpr ⟨mem_univ _,hy⟩)
  refine ⟨z,hO,?_,?_⟩
  · intro hi
    obtain ⟨⟨hW,hR,hM⟩,h1⟩ := hd.1 hi
    have hWidth := (RankTenJoint.labeled_selected_shape hImg hAdj z.independent).2
    have hsC : pop13 s = S.card := (pop13_correct _).trans (bitCount_setWord S)
    have ht : pop13 (row p.rows i &&& s) = contacts F S i :=
      (pop13_correct _).trans (bitCount_contacts hRows S i)
    have zn := z.size
    change z.J.card = I.card + z.steps at zn
    change bareDegree G (e i)-z.steps-contacts F S i ≤ _ at hRet
    change S.card = (z.J ∩ H).card at hWidth
    exact ⟨by omega,by omega,hM,hZero h1⟩
  · intro c hc hi
    obtain ⟨hMask,h1⟩ := hd.2 c hc hi
    exact ⟨hMask,hZero h1⟩

#print axioms selected_highs_of_drop_scan
end Erdos151.Order67.RankTwelveProfile
