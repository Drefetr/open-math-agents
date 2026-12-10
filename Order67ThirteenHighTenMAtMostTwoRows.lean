import Order67ThirteenHighTenMAtMostTwoSupport

/-! Exact residual rows after the selected-seven profile. -/

namespace Erdos151.Order67.ElevenHighThirteen

open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (markedShortage)

noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_mle2_selected_seven_exact_rows
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hB : ∀ v ∈ H, bareDegree G v ≤ 9) (hH : H.card = 13)
    (hSpokes : ∀ x ∈ H, spokes G H x ≤ 7)
    (hm : (H.filter (fun x => spokes G H x = 7)).card ≤ 2)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    {v : Fin 67} (hv : v ∈ H \ K) (hvb : bareDegree G v = 9)
    (hv6 : spokes G H v = 6) (hWidth : (K ∩ H).card = 5)
    (hKeep : 5 ≤ bareContacts G (K \ H) v)
    (hSum : 44 ≤ ∑ x ∈ K ∩ H, bareDegree G x)
    (hSelected : ∃ x ∈ K ∩ H, spokes G H x = 7) :
    let M := H.filter (fun x => spokes G H x = 7)
    let delta := ∑ x ∈ K ∩ H, (7 - spokes G H x)
    (M.card = 1 ∧ 4 ≤ delta ∧ delta ≤ 8 ∧ (M \ K).card = 0) ∨
    (M.card = 2 ∧ 4 ≤ delta ∧ delta ≤ 6 ∧ (M \ K).card = 1) := by
  classical
  dsimp
  let M := H.filter (fun x => spokes G H x = 7)
  let delta := ∑ x ∈ K ∩ H, (7 - spokes G H x)
  obtain ⟨w, hw, hw7, hwb, hOther, hOnly, hDeltaRest, hOmittedLe,
      hShort, hCombined⟩ := thirteen_ten_mle2_successor_selected_seven_profile
    hG hNo14 hAlpha hLow hB hH hSpokes hm hK hK10 hv hvb hv6 hWidth hKeep hSum hSelected
  have hDeltaLower : 4 ≤ delta := by
    have hsplit := Finset.sum_erase_add (K ∩ H) (fun x => 7 - spokes G H x) hw
    have hwTerm : 7 - spokes G H w = 0 := by rw [hw7]
    dsimp [delta]
    rw [← hsplit, hwTerm]
    exact hDeltaRest
  have hMcard : 1 ≤ M.card := by
    have hwH := (mem_inter.mp hw).2
    have hwM : w ∈ M := mem_filter.mpr ⟨hwH, hw7⟩
    exact Nat.succ_le_of_lt (card_pos.mpr ⟨w, hwM⟩)
  have hMcap : M.card ≤ 2 := by simpa [M] using hm
  have hSelEq : K ∩ M = {w} := by
    ext x
    constructor
    · intro hx
      have hxK := (mem_inter.mp hx).1
      have hxM := (mem_inter.mp hx).2
      have hxH := (mem_filter.mp hxM).1
      have hx7 := (mem_filter.mp hxM).2
      have hxKH : x ∈ K ∩ H := mem_inter.mpr ⟨hxK, hxH⟩
      have heq := hOnly x hxKH hx7
      simpa [heq]
    · intro hx
      have : x = w := mem_singleton.mp hx
      subst x
      exact mem_inter.mpr ⟨(mem_inter.mp hw).1, mem_filter.mpr ⟨(mem_inter.mp hw).2, hw7⟩⟩
  have hOmittedEq : (M \ K).card = M.card - 1 := by
    have hsplit := card_sdiff_add_card_inter M K
    rw [inter_comm M K] at hsplit
    change (M \ K).card + (K ∩ M).card = M.card at hsplit
    rw [hSelEq] at hsplit
    simp at hsplit
    omega
  have hCombined' : delta + 2 * (M.card - 1) ≤ 8 := by simpa [delta, M] using hCombined
  have hRestRange : 4 ≤ delta ∧ delta + 2 * (M.card - 1) ≤ 8 := ⟨hDeltaLower, hCombined'⟩
  have hMbranch : M.card = 1 ∨ M.card = 2 := by omega
  rcases hMbranch with hm1 | hm2
  · left
    have hdelta : delta ≤ 8 := by omega
    have hmiss : (M \ K).card = 0 := by rw [hOmittedEq, hm1]
    exact ⟨hm1, hDeltaLower, hdelta, hmiss⟩
  · right
    have hdelta : delta ≤ 6 := by omega
    have hmiss : (M \ K).card = 1 := by rw [hOmittedEq, hm2]
    exact ⟨hm2, hDeltaLower, hdelta, hmiss⟩

#print axioms thirteen_ten_mle2_selected_seven_exact_rows

end

end Erdos151.Order67.ElevenHighThirteen