import Order67PEmptySevenMixedIsolateTerminal

/-! Singleton contacts in the exceptional seven-hub profile with one double. -/

namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_seven_mixed_isolate_one_double_single_contact
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter (fun y => spokes G H y = 8)).card = 7) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∀ z ∈ U, bareContacts G H z = 0 →
    ∀ p ∈ X, bareContacts G U p = 2 →
    (X.filter (fun y => bareContacts G U y = 1)).card = 4 →
    ∃ q ∈ X, p ≠ q ∧ bareContacts G U q = 0 ∧
      ∃ s ∈ X, bareContacts G U s = 1 ∧ Bare G s p ∧ ¬ Bare G s q := by
  intro U X z hz hz0 p hp hp2 hFour
  obtain ⟨hp10,hp6,q,hq,hpq,hNotAdj,hq0,_,_,hCross⟩ :=
    noP_seven_mixed_isolate_double_crossings hG hNo14 hH hLow hSpokes hAlpha hP
      hCount z hz hz0 p hp hp2
  have hUH : U ⊆ H := filter_subset _ _
  have hX : X.card = 6 := by
    change (H \ U).card = 6
    rw [card_sdiff_of_subset hUH, hH, show U.card = 7 from hCount]
  let PQ : Finset (Fin 67) := {p,q}
  have hPQ : PQ ⊆ X := by
    intro x hx
    rcases mem_insert.mp hx with rfl | hx
    · exact hp
    · obtain rfl := mem_singleton.mp hx
      exact hq
  have hEq : X.filter (fun y => bareContacts G U y = 1) = X \ PQ := by
    apply eq_of_subset_of_card_le
    · intro y hy
      obtain ⟨hyX,hy1⟩ := mem_filter.mp hy
      refine mem_sdiff.mpr ⟨hyX,fun h => ?_⟩
      rcases mem_insert.mp h with he | he
      · exact (by decide : (2 : ℕ) ≠ 1) (hp2.symm.trans (he ▸ hy1))
      · have ey := mem_singleton.mp he
        exact (by decide : (0 : ℕ) ≠ 1) (hq0.symm.trans (ey ▸ hy1))
    · rw [card_sdiff_of_subset hPQ, hX, hFour]
      simp [PQ,hpq]
  obtain ⟨hCut,hCutEq⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
  have hPart := bareContacts_partition (G := G) (I := H) (H := U) p
  rw [inter_eq_right.mpr hUH] at hPart
  change bareContacts G X p + bareContacts G U p = bareContacts G H p at hPart
  have hPos : 0 < bareContacts G X p := by omega
  obtain ⟨s,hs⟩ := card_pos.mp hPos
  obtain ⟨hsX,hps⟩ := mem_filter.mp hs
  have hsOut : s ∈ X \ PQ := by
    refine mem_sdiff.mpr ⟨hsX,fun h => ?_⟩
    rcases mem_insert.mp h with rfl | h
    · exact hps.1.ne rfl
    · obtain rfl := mem_singleton.mp h
      exact hNotAdj hps.1
  have hs1 := (mem_filter.mp (hEq.symm ▸ hsOut)).2
  have hsp : Bare G s p := ⟨hps.1.symm,fun ⟨c,hcs,hcp⟩ => hps.2 ⟨c,hcp,hcs⟩⟩
  refine ⟨q,hq,hpq,hq0,s,hsX,hs1,hsp,fun hsq => ?_⟩
  have hBoth : PQ.filter (Bare G s) = PQ := by
    apply filter_eq_self.mpr
    intro y hy
    rcases mem_insert.mp hy with rfl | hy
    · exact hsp
    · obtain rfl := mem_singleton.mp hy
      exact hsq
  have hTwo : bareContacts G PQ s = 2 := by
    change (PQ.filter (Bare G s)).card = 2
    rw [hBoth]
    simp [PQ,hpq]
  have hCrossS := hCross s hsOut
  change bareContacts G PQ s + bareContacts G U s = 2 at hCrossS
  omega

#print axioms noP_seven_mixed_isolate_one_double_single_contact
end Erdos151.Order67.ThirteenHighThirteen
