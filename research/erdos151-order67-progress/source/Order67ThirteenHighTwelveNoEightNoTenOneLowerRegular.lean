import Order67ThirteenHighTwelveNoEightNoTenOneLowerTypes

/-! The twelve grade-nine highs have bare degree two within their own set. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing (flipBare sum_outside_contacts)

open Classical in
theorem rank_twelve_no_eight_no_ten_one_lower_regular
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a u : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v ≤ 9)
    (haH : a ∈ H) (ha9 : bareDegree G a = 9) (ha7 : spokes G H a = 7)
    (huH : u ∈ H) (hu8 : bareDegree G u ≤ 8)
    (hOnly : ∀ v ∈ H, v ≠ u → bareDegree G v = 9) :
    ∀ v ∈ H.erase u, bareContacts G (H.erase u) v = 2 := by
  intro v hv
  obtain ⟨hvu, hvH⟩ := mem_erase.mp hv
  have hv9 := hOnly v hvH hvu
  have hCut := bare_row_cut (G := G) (H := H) v
  have hPart := bareContacts_partition (G := G) (I := H) (H := {u}) v
  rw [inter_eq_right.mpr (singleton_subset_iff.mpr huH), sdiff_singleton_eq_erase] at hPart
  rcases rank_twelve_no_eight_no_ten_one_lower_types ctx hH hAlpha hSp hB haH ha9 ha7 huH hu8 hOnly
    v hvH hvu with hv7 | ⟨hv6, huv⟩
  · have hMiss : ¬ Bare G v u := by
      intro h
      have := rank_twelve_no_eight_no_ten_a_high_neighbor_grade_nine ctx hH hAlpha hSp hB
        hvH hv9 hv7 huH h
      omega
    have hZero : bareContacts G {u} v = 0 := by
      have he : ({u} : Finset _).filter (Bare G v) = ∅ := filter_eq_empty_iff.mpr
        (fun w hw => by simpa only [mem_singleton.mp hw] using hMiss)
      unfold bareContacts
      rw [he, card_empty]
    omega
  · have hOne : bareContacts G {u} v = 1 := by
      have he : ({u} : Finset _).filter (Bare G v) = {u} := filter_eq_self.mpr
        (fun w hw => by simpa only [mem_singleton.mp hw] using flipBare huv)
      unfold bareContacts
      rw [he, card_singleton]
    omega

open Classical in
theorem rank_twelve_regular_high_support_cap
    {G : SimpleGraph (Fin 67)} {P S : Finset (Fin 67)}
    (hP : P.card = 12) (hDeg : ∀ v ∈ P, bareContacts G P v = 2)
    (hSP : S ⊆ P) (hInd : G.IsIndepSet S) :
    S.card ≤ 6 ∧ (S.card = 6 → ∀ v ∈ P \ S, bareContacts G S v = 2) := by
  have hCap (v : Fin 67) (hv : v ∈ P \ S) : bareContacts G S v ≤ 2 := by
    have hc := card_le_card (filter_subset_filter (Bare G v) hSP)
    change bareContacts G S v ≤ bareContacts G P v at hc
    exact hc.trans (hDeg v (mem_sdiff.mp hv).1).le
  have hSum : (∑ v ∈ P \ S, bareContacts G S v) = 2 * S.card := by
    rw [sum_outside_contacts hInd]
    have he : (∑ v ∈ S, bareContacts G P v) = ∑ _v ∈ S, (2 : ℕ) :=
      sum_congr rfl (fun v hv => hDeg v (hSP hv))
    simp [he, Nat.mul_comm]
  have hUpper : (∑ v ∈ P \ S, bareContacts G S v) ≤ 2 * (P \ S).card := by
    simpa [Nat.mul_comm] using (sum_le_sum hCap)
  have hOut := card_sdiff_of_subset hSP
  refine ⟨by omega, fun hS v hv => ?_⟩
  have hSplit := sum_erase_add (P \ S) (bareContacts G S) hv
  have hCard := card_erase_of_mem hv
  have hRest : (∑ x ∈ (P \ S).erase v, bareContacts G S x) ≤ 2 * ((P \ S).erase v).card := by
    simpa [Nat.mul_comm] using
      (sum_le_sum (s := (P \ S).erase v) (g := fun _ => (2 : ℕ))
        (fun x hx => hCap x (mem_of_mem_erase hx)))
  have := hCap v hv
  omega

#print axioms rank_twelve_no_eight_no_ten_one_lower_regular
#print axioms rank_twelve_regular_high_support_cap
end Erdos151.Order67
