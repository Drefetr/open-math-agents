import Order67ThirteenHighTwelveNoEightAllNineAProbe
import Order67ThirteenHighTwelveBareSupportSmall

/-! Without six-spoke highs, a small A set cannot supply all of its required bipartition sides. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bare_row_cut)
open RankTwelveCrossing

open Classical in
theorem rank_twelve_no_eight_all_nine_no_six_large_exterior_impossible
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {a : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ v ∈ H, spokes G H v ≤ 7) (hB : ∀ v ∈ H, bareDegree G v = 9)
    (hNoSix : ∀ v ∈ H, spokes G H v ≠ 6) (haH : a ∈ H) (ha7 : spokes G H a = 7)
    (hA8 : (H.filter (fun v => spokes G H v = 7)).card ≤ 8) : False := by
  let A := H.filter (fun v => spokes G H v = 7)
  change A.card ≤ 8 at hA8
  have hAH : A ⊆ H := filter_subset _ _
  have haA : a ∈ A := mem_filter.mpr ⟨haH, ha7⟩
  have hAFull (v : Fin 67) (hv : v ∈ A) : bareContacts G H v = 2 := by
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
    have h := (bare_row_cut (G := G) (H := H) v).1
    rw [(bare_row_cut (G := G) (H := H) v).2, hB v hvH, hv7] at h
    omega
  have hADeg (v : Fin 67) (hv : v ∈ A) : 1 ≤ bareContacts G A v ∧ bareContacts G A v ≤ 2 := by
    have hUp := card_le_card (filter_subset_filter (Bare G v) hAH)
    change bareContacts G A v ≤ bareContacts G H v at hUp
    have hv2 := hAFull v hv
    refine ⟨?_, hv2 ▸ hUp⟩
    by_contra! h
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
    obtain ⟨S, _, _, _, _, hKeep, hOne, _, _⟩ :=
      rank_twelve_no_eight_all_nine_a_probe_without_six ctx hH hAlpha hSp hB hNoSix hvH hv7
    have hs : H.filter (Bare G v) ⊆ S \ A := by
      intro q hq
      refine mem_sdiff.mpr ⟨hKeep hq, ?_⟩
      intro hqA
      have hp : 0 < bareContacts G A v := card_pos.mpr ⟨q, mem_filter.mpr ⟨hqA, (mem_filter.mp hq).2⟩⟩
      omega
    have hc := (card_le_card hs).trans hOne
    change bareContacts G H v ≤ 1 at hc
    omega
  have hProbe (v : Fin 67) (hv : v ∈ A) : ∃ X : Finset (Fin 67), X ⊆ A ∧ X.card = 5 ∧ v ∉ X ∧
      ∀ x ∈ A, ∀ y ∈ A, Bare G x y → (x ∈ X ↔ y ∉ X) := by
    obtain ⟨hvH, hv7⟩ := mem_filter.mp hv
    obtain ⟨S, hSH, hSInd, hS6, hvS, _, hOne, _, hCols⟩ :=
      rank_twelve_no_eight_all_nine_a_probe_without_six ctx hH hAlpha hSp hB hNoSix hvH hv7
    let X := S ∩ A
    have hXSub : X ⊆ A := inter_subset_right
    have hXInd (x : Fin 67) (hx : x ∈ X) (y : Fin 67) (hy : y ∈ X) : ¬ Bare G x y :=
      fun h => hSInd (mem_inter.mp hx).1 (mem_inter.mp hy).1 h.1.ne h.1
    have hCap := bare_independent_size_of_degree_one_or_two hADeg hXSub hXInd
    have hCard := card_sdiff_add_card_inter S A
    change (S \ A).card ≤ 1 at hOne
    change (S \ A).card + X.card = S.card at hCard
    have hX5 : X.card = 5 := by omega
    have hSome : (S \ A).Nonempty := card_pos.mp (by omega)
    have hSat := hCols hSome
    refine ⟨X, hXSub, hX5, fun h => hvS (mem_inter.mp h).1, ?_⟩
    intro x hx y hy hxy
    refine ⟨fun hxX hyX => hXInd x hxX y hyX hxy, fun hyX => ?_⟩
    have hyS : y ∉ S := fun h => hyX (mem_inter.mpr ⟨h, hy⟩)
    have hy2 := hSat y (mem_sdiff.mpr ⟨hAH hy, hyS⟩)
    have hFull := hAFull y hy
    have hxS := neighbor_mem_of_full_contacts hSH (by omega : bareContacts G H y ≤ bareContacts G S y)
      (hAH hx) (flipBare hxy)
    exact mem_inter.mpr ⟨hxS, hx⟩
  obtain ⟨S, hSP, hS5, _, hS⟩ := hProbe a haA
  obtain ⟨x, hx, hAlways⟩ := bare_small_five_bipartition_required_vertex hA8 hADeg hSP hS5 hS
  obtain ⟨T, hTP, hT5, hxT, hT⟩ := hProbe x hx
  exact hxT (hAlways T hTP hT5 hT)

#print axioms rank_twelve_no_eight_all_nine_no_six_large_exterior_impossible
end Erdos151.Order67
