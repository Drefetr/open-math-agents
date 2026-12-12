import Order67ThirteenHighTwelveThreeMarksSixSpokesPrivate

/-! With a grade-nine ceiling each marked high owns a low among the actual thirteen-high fibres. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ElevenHighThirteen (spokes lows)
open ManyHigh (bareRow)
open RankTwelveCrossing (flipBare)
open scoped Classical

theorem twice_retained_low_le_private_add_incidence {G : SimpleGraph (Fin 67)} {H I : Finset (Fin 67)}
    (e : Endpoint G H I) {u : Fin 67} (hu : u ∈ H) :
    2*e.retainedLow u ≤ (highBarePrivateFiber G H u).card + ∑ l ∈ e.J \ H, bareContacts G H l := by
  let L := e.J \ H
  let P := highBarePrivateFiber G H u
  have hPoint (l : Fin 67) (hl : l ∈ L) :
      (if Bare G u l then 2 else 0) ≤ (if l ∈ P then 1 else 0) + bareContacts G H l := by
    by_cases hb : Bare G u l
    · have hOne : 1 ≤ bareContacts G H l :=
        card_pos.mpr ⟨u,mem_filter.mpr ⟨hu,flipBare hb⟩⟩
      by_cases hp : l ∈ P
      · simp only [hb,hp,if_true]; omega
      · have hn : ¬ (∀ y ∈ H, Bare G y l → y = u) := fun he =>
          hp (mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hl).2⟩,hb,he⟩)
        push_neg at hn
        obtain ⟨y,hy,hyb,hyu⟩ := hn
        have hPair : ({y,u} : Finset (Fin 67)) ⊆ H.filter (Bare G l) :=
          insert_subset (mem_filter.mpr ⟨hy,flipBare hyb⟩)
            (singleton_subset_iff.mpr (mem_filter.mpr ⟨hu,flipBare hb⟩))
        have hTwo : 2 ≤ bareContacts G H l := by simpa [bareContacts,hyu] using card_le_card hPair
        simpa [hb,hp] using hTwo
    · simp [hb]
  have hSum := sum_le_sum hPoint
  rw [sum_add_distrib,← sum_filter,← sum_filter] at hSum
  simp only [sum_const,smul_eq_mul,mul_one] at hSum
  have hSub : L.filter (fun l => l ∈ P) ⊆ P := fun _ hl => (mem_filter.mp hl).2
  have hp := card_le_card hSub
  change e.retainedLow u * 2 ≤ _ at hSum
  change 2*e.retainedLow u ≤ P.card + ∑ l ∈ L, bareContacts G H l
  omega

theorem few_marks_grade_nine_private_low {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (ha : G.indepNum = 12)
    (h : Conclusion G H) (hCap : ∀ z ∈ H, bareDegree G z ≤ 9)
    (hm : (H.filter (fun z => spokes G H z = 8)).card ≤ 3)
    {u : Fin 67} (hu : u ∈ H) (h8 : spokes G H u = 8) :
    1 ≤ (highBarePrivateFiber G H u).card := by
  obtain ⟨e⟩ := LocalEndpoint.exists_endpoint (H := H) (TwelveHighUpper.bare_row_independent (G := G) u)
  have hb := marked_grade h u hu h8
  have hStart := (TwelveHighUpper.bare_row_card (G := G) u).trans hb
  obtain ⟨hout,_,_,hf,hEff⟩ := LocalEndpoint.ordinary_probe_floor ctx ha.le (by omega : 7 ≤ (bareRow G u).card)
    (fun _ hz => (mem_filter.mp hz).2.1) e
  have huM : u ∈ e.marks := mem_filter.mpr ⟨hu,h8⟩
  have hK := card_le_card (show e.J ∩ e.marks ⊆ e.marks.erase u from
    fun j hj => mem_erase.mpr ⟨fun he => hout (he ▸ (mem_inter.mp hj).1),(mem_inter.mp hj).2⟩)
  rw [card_erase_of_mem huM] at hK
  change e.markCount ≤ e.marks.card - 1 at hK
  change e.marks.card ≤ 3 at hm
  obtain ⟨hs,hw,hr,ht⟩ := e.bare_row_bounds
  have hRaw := ctx.raw_partition_bound e.J
  have hUpper := sum_le_sum (s := e.J ∩ H) (fun j hj => hCap j (mem_inter.mp hj).2)
  rw [sum_const,smul_eq_mul] at hUpper
  change _ ≤ e.width*9 at hUpper
  change e.raw ≤ 5*(e.J \ H).card + _ at hRaw
  have hPart := card_sdiff_add_card_inter e.J H
  change (e.J \ H).card + e.width = e.J.card at hPart
  have hFloor := e.raw_root_floor ctx hu hout
  have hCount := twice_retained_low_le_private_add_incidence e hu
  have hBal := e.exact_balance ctx hH
  rcases hf with hCase | hCase | hCase | hCase <;> omega

#print axioms twice_retained_low_le_private_add_incidence
#print axioms few_marks_grade_nine_private_low
end Erdos151.Order67.AfterIsolation
