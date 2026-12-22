import Order67ThirteenHighTwelveNoEightAllNineSevenAStar
import Order67ThirteenHighTwelveNoEightEightAStarProbes
import Order67ThirteenHighTwelveRegularFourMarkSupports

/-! Five marked vertices with two available terminal slots force three four-cycles. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_seven_a_star_four_cycles
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {w : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hwH : w ∈ H) (hw4 : spokes G H w = 4)
    (hA7 : (H.filter (fun v => spokes G H v = 7)).card = 7) :
    let P := H.erase w
    ∃ S ⊆ P, G.IsIndepSet S ∧ S.card = 6 ∧
      ∃ F : Finset (Finset (Fin 67)), F.card = 3 ∧ F.biUnion id = P ∧ (F : Set (Finset (Fin 67))).PairwiseDisjoint id ∧
        ∀ C ∈ F, C.card = 4 ∧ ∀ u ∈ C, ∀ v ∈ P, Bare G u v → v ∈ C := by
  intro P
  let A := H.filter (fun v => spokes G H v = 7)
  let M := H.filter (fun v => spokes G H v = 6)
  let Q := oneLowerAProbe G H P
  obtain ⟨hM5, hPart, hW, hReg⟩ := rank_twelve_no_eight_all_nine_seven_a_four_spoke_star ctx hH hAlpha hSp hB hwH hw4 hA7
  change M.card = 5 at hM5
  change P = A ∪ M at hPart
  change H.filter (Bare G w) = M at hW
  change ∀ v ∈ P, bareContacts G P v = 2 at hReg
  have hP12 : P.card = 12 := by change (H.erase w).card = 12; rw [card_erase_of_mem hwH, hH]
  have hMP : M ⊆ P := fun v hv => hPart.symm ▸ mem_union_right _ hv
  have hMI (v : Fin 67) (hv : v ∈ M) (u : Fin 67) (hu : u ∈ M) : ¬ Bare G v u :=
    fun h => h.2 ⟨w, (mem_filter.mp (hW.symm ▸ hv)).2.1, (mem_filter.mp (hW.symm ▸ hu)).2.1⟩
  have hOmitHub (S : Finset (Fin 67)) (_ : S ⊆ H) (_ : G.IsIndepSet S) (_ : S.card = 6)
      (hDef : (∑ v ∈ S, (7 - spokes G H v)) ≤ 2) (_ : ∀ v ∈ H \ S, bareContacts G S v ≤ 2) : w ∉ S := by
    intro h
    have h := single_le_sum (s := S) (f := fun v => 7 - spokes G H v) (fun _ _ => Nat.zero_le _) h
    omega
  have hProbe (a : Fin 67) (ha : a ∈ A) : ∃ S ∈ Q, a ∉ S := by
    obtain ⟨haH, ha7⟩ := mem_filter.mp ha
    obtain ⟨S, hS, haS, _⟩ := rank_twelve_eight_a_star_actual_probe ctx hH hAlpha hSp hB hwH haH ha7 hReg hOmitHub
    exact ⟨S, hS, haS⟩
  have hSub (S : Finset (Fin 67)) (hS : S ∈ Q) : S ⊆ P := hS.1
  have hI (S : Finset (Fin 67)) (hS : S ∈ Q) : G.IsIndepSet S := by
    obtain ⟨_, J, _, _, _, _, hJ, _, _, _, rfl, _, _⟩ := hS
    exact hJ.mono (coe_subset.mpr inter_subset_left)
  have hWidth (S : Finset (Fin 67)) (hS : S ∈ Q) : S.card = 6 := by
    obtain ⟨_, J, _, _, _, _, _, _, _, hWidth, rfl, _, _⟩ := hS
    exact hWidth
  have hCount (S : Finset (Fin 67)) (hS : S ∈ Q) : (S ∩ M).card ≤ 2 := by
    obtain ⟨_, J, a, haH, _, _, hJ, _, hJ11, _, rfl, hRet, _⟩ := hS
    have hD := rank_twelve_eleven_retaining_five_deficit_le_two ctx hH hAlpha hSp haH hJ hJ11 hRet
    let B := (J ∩ H) ∩ M
    have hOne (v : Fin 67) (hv : v ∈ B) : 7 - spokes G H v = 1 := by rw [(mem_filter.mp (mem_inter.mp hv).2).2]
    have hSum : (∑ v ∈ B, (7 - spokes G H v)) = B.card := by
      rw [show (∑ v ∈ B, (7 - spokes G H v)) = ∑ _v ∈ B, (1 : ℕ) from sum_congr rfl hOne, sum_const, smul_eq_mul, mul_one]
    have hUp := sum_le_sum_of_subset_of_nonneg (f := fun v => 7 - spokes G H v)
      (show B ⊆ J ∩ H from inter_subset_left) (fun _ _ _ => Nat.zero_le _)
    change (∑ v ∈ B, (7 - spokes G H v)) ≤ _ at hUp
    change B.card ≤ 2
    omega
  have hOmit (a : Fin 67) (ha : a ∈ P \ M) : ∃ S ∈ Q, a ∉ S :=
    hProbe a ((mem_union.mp (hPart ▸ (mem_sdiff.mp ha).1)).resolve_right (mem_sdiff.mp ha).2)
  have hSome : Q.Nonempty := by
    have h : 0 < A.card := by change A.card = 7 at hA7; omega
    obtain ⟨a, ha⟩ := card_pos.mp h
    obtain ⟨S, hS, _⟩ := hProbe a ha
    exact ⟨S, hS⟩
  have hNo (X : Finset (Fin 67)) (hX : X ∈ Q) (Y : Finset (Fin 67)) (hY : Y ∈ Q)
      (_ : Disjoint X Y) (he : X ∪ Y = P) : False := by
    have hc : M ⊆ (X ∩ M) ∪ (Y ∩ M) := by
      intro v hv
      have h : v ∈ X ∪ Y := he.symm ▸ hMP hv
      exact (mem_union.mp h).elim (fun h => mem_union_left _ (mem_inter.mpr ⟨h,hv⟩))
        (fun h => mem_union_right _ (mem_inter.mpr ⟨h,hv⟩))
    have h := (card_le_card hc).trans (card_union_le _ _)
    have hX2 := hCount X hX
    have hY2 := hCount Y hY
    omega
  obtain ⟨C₀, C₁, C₂, hUnion, h01, h02, h12, hShape, S, hS, _⟩ :=
    regular_four_mark_supports hP12 hReg hMP (by omega : 4 ≤ M.card) hMI hSome hSub hI hWidth hCount hOmit hNo
  let F : Finset (Finset (Fin 67)) := {C₀,C₁,C₂}
  have h4 (C : Finset (Fin 67)) (hC : C ∈ F) := (hShape C hC).1
  have hNe (C D : Finset (Fin 67)) (hC : C ∈ F) (h : Disjoint C D) : C ≠ D := by
    intro he
    have h4 := h4 C hC
    have hd := he.symm ▸ h
    have hEmpty : C = ∅ := disjoint_self.mp hd
    rw [hEmpty, card_empty] at h4
    omega
  have h₀ : C₀ ∈ F := by simp [F]
  have h₁ : C₁ ∈ F := by simp [F]
  have hF3 : F.card = 3 := card_eq_three.mpr ⟨C₀, C₁, C₂, hNe C₀ C₁ h₀ h01, hNe C₀ C₂ h₀ h02, hNe C₁ C₂ h₁ h12, rfl⟩
  have hCover : F.biUnion id = P := by simpa [F, biUnion_insert, union_assoc] using hUnion
  have hSep : (F : Set (Finset (Fin 67))).PairwiseDisjoint id := by
    intro C hC D hD hne
    change C ∈ F at hC
    change D ∈ F at hD
    simp only [F, mem_insert, mem_singleton] at hC hD
    rcases hC with h | h | h <;> rcases hD with e | e | e <;> subst C <;> subst D <;>
      first | exact (hne rfl).elim | exact h01 | exact h01.symm | exact h02 | exact h02.symm | exact h12 | exact h12.symm
  exact ⟨S, hSub S hS, hI S hS, hWidth S hS, F, hF3, hCover, hSep, hShape⟩

#print axioms rank_twelve_seven_a_star_four_cycles
end Erdos151.Order67
