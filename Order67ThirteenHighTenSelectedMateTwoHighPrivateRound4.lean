import Order67ThirteenHighTenSelectedMateDeltaSixFourCycleRound4
/-! Two low replacements cannot remove two of five selected high anchors. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}

open Classical in
theorem thirteen_ten_maximum_width_four_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {I : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI10 : I.card = 10) :
    4 ≤ (I ∩ H).card := by
  have hFloor := effective_floor_at_local_ten hG hNo14 hI
    (ordinary_local_of_maximum_independent hI (hI10.trans hAlpha.symm)) hI10
  have hRaw := bareDegree_sum_eq_effective_add_excess hI
  have hCap := independent_bare_sum_high_low_cap (I := I) hLow (fun v hv => hGrade v (mem_inter.mp hv).2)
  have hPart := card_sdiff_add_card_inter I H
  change 63 ≤ ∑ x ∈ univ \ I, min (bareContacts G I x) 2 at hFloor
  omega

open Classical in
theorem thirteen_ten_low_two_anchor_private_group_le_one_round4
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hAlpha : G.indepNum = 10) (hLow : ∀ x ∉ H, bareDegree G x ≤ 5)
    (hGrade : ∀ x ∈ H, bareDegree G x ≤ 9)
    {K : Finset (Fin 67)} (hK : G.IsIndepSet K) (hK10 : K.card = 10)
    (hWidth : (K ∩ H).card = 5)
    {y t x₁ x₂ : Fin 67} (hy : y ∈ K ∩ H) (ht : t ∈ K ∩ H) (hyt : y ≠ t)
    (hx₁low : x₁ ∉ H) (hx₂low : x₂ ∉ H) (hxne : x₁ ≠ x₂)
    (hy₁ : Bare G y x₁) (hy₂ : Bare G y x₂)
    (hPrivate₁ : ∀ a ∈ K, a ≠ y → a ≠ t → ¬ G.Adj x₁ a)
    (hPrivate₂ : ∀ a ∈ K, a ≠ y → a ≠ t → ¬ G.Adj x₂ a) : False := by
  have hx₁K : x₁ ∉ K := by
    intro hx
    exact hK (mem_inter.mp hy).1 hx hy₁.1.ne hy₁.1
  have hx₂K : x₂ ∉ K := by
    intro hx
    exact hK (mem_inter.mp hy).1 hx hy₂.1.ne hy₂.1
  have hxMiss : ¬ G.Adj x₁ x₂ := by
    intro h
    exact hy₁.2 ⟨x₂,hy₂.1.symm,h.symm⟩
  let J := (K.erase y).erase t
  let I := insert x₁ (insert x₂ J)
  have htKy : t ∈ K.erase y := mem_erase.mpr ⟨hyt.symm,(mem_inter.mp ht).1⟩
  have hJ8 : J.card = 8 := by
    change ((K.erase y).erase t).card = 8
    rw [card_erase_of_mem htKy,card_erase_of_mem (mem_inter.mp hy).1,hK10]
  have hJsub : J ⊆ K := (erase_subset _ _).trans (erase_subset _ _)
  have hx₁J : x₁ ∉ J := fun h => hx₁K (hJsub h)
  have hx₂J : x₂ ∉ J := fun h => hx₂K (hJsub h)
  have hI10 : I.card = 10 := by
    change (insert x₁ (insert x₂ J)).card = 10
    rw [card_insert_of_notMem (by simp [hxne,hx₁J]), card_insert_of_notMem hx₂J,hJ8]
  have hJInd : G.IsIndepSet J := hK.mono (coe_subset.mpr hJsub)
  have hMiss₁ (a : Fin 67) (ha : a ∈ J) : ¬ G.Adj x₁ a :=
    hPrivate₁ a (hJsub ha) (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1
  have hMiss₂ (a : Fin 67) (ha : a ∈ J) : ¬ G.Adj x₂ a :=
    hPrivate₂ a (hJsub ha) (mem_erase.mp (mem_erase.mp ha).2).1 (mem_erase.mp ha).1
  have hIInd : G.IsIndepSet I := by
    intro a ha b hb hab hadj
    change a ∈ insert x₁ (insert x₂ J) at ha
    change b ∈ insert x₁ (insert x₂ J) at hb
    simp only [mem_insert] at ha hb
    rcases ha with rfl | rfl | ha
    · rcases hb with rfl | rfl | hb
      · exact hab rfl
      · exact hxMiss hadj
      · exact hMiss₁ b hb hadj
    · rcases hb with rfl | rfl | hb
      · exact hxMiss hadj.symm
      · exact hab rfl
      · exact hMiss₂ b hb hadj
    · rcases hb with rfl | rfl | hb
      · exact hMiss₁ a ha hadj.symm
      · exact hMiss₂ a ha hadj.symm
      · exact hJInd ha hb hab hadj
  have hJHigh : J ∩ H ⊆ ((K ∩ H).erase y).erase t := by
    intro a ha
    have haJ := (mem_inter.mp ha).1
    exact mem_erase.mpr ⟨(mem_erase.mp haJ).1,mem_erase.mpr
      ⟨(mem_erase.mp (mem_erase.mp haJ).2).1,mem_inter.mpr ⟨hJsub haJ,(mem_inter.mp ha).2⟩⟩⟩
  have htHigh : t ∈ (K ∩ H).erase y := mem_erase.mpr ⟨hyt.symm,ht⟩
  have hHigh3 : (((K ∩ H).erase y).erase t).card = 3 := by
    rw [card_erase_of_mem htHigh,card_erase_of_mem hy,hWidth]
  have hIHigh : I ∩ H ⊆ J ∩ H := by
    intro a ha
    have haH := (mem_inter.mp ha).2
    have haI := (mem_inter.mp ha).1
    change a ∈ insert x₁ (insert x₂ J) at haI
    rcases mem_insert.mp haI with rfl | haI
    · exact False.elim (hx₁low haH)
    rcases mem_insert.mp haI with rfl | haI
    · exact False.elim (hx₂low haH)
    · exact mem_inter.mpr ⟨haI,haH⟩
  have hBound := (card_le_card (hIHigh.trans hJHigh)).trans_eq hHigh3
  have hFloor := thirteen_ten_maximum_width_four_round4 hG hNo14 hAlpha hLow hGrade hIInd hI10
  omega

#print axioms thirteen_ten_maximum_width_four_round4
#print axioms thirteen_ten_low_two_anchor_private_group_le_one_round4
end
end Erdos151.Order67.ElevenHighThirteen
