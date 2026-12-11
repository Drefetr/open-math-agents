import Order67ThirteenHighTwelveNoEightNoNineSevenNear

/-! The seven low spokes have at least sixteen ordinary incidences to highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (lows spokes)

open Classical in
theorem rank_twelve_no_eight_no_nine_seven_low_cut
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {v : Fin 67}
    (ctx : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 12)
    (hSp : ∀ w ∈ H, spokes G H w ≤ 7) (hB : ∀ w ∈ H, bareDegree G w ≤ 9)
    (hNoA : ∀ w ∈ H, spokes G H w = 7 → bareDegree G w ≤ 8)
    (hvH : v ∈ H) (hv7 : spokes G H v = 7) :
    let C := (lows H).filter (Bare G v)
    16 ≤ ∑ w ∈ H, (C.filter (G.Adj w)).card := by
  intro C
  let M := H.filter fun w => ∀ a ∈ C, ¬ G.Adj w a
  have hC7 : C.card = 7 := hv7
  have hCL (a : Fin 67) (ha : a ∈ C) : a ∉ H := (mem_sdiff.mp (mem_filter.mp ha).1).2
  have hCInd : G.IsIndepSet C := bareNeighbors_independent G (lows H) v
  have hClique : G.IsClique (M : Set (Fin 67)) := by
    intro x hx y hy hxy
    by_contra hn
    obtain ⟨hxH, hxM⟩ := mem_filter.mp hx
    obtain ⟨hyH, hyM⟩ := mem_filter.mp hy
    let I := insert x (insert y C)
    have hI : G.IsIndepSet I := indep_insert_of_misses (indep_insert_of_misses hCInd hyM) (by
      intro a ha
      rcases mem_insert.mp ha with rfl | haC
      · exact hn
      · exact hxM a haC)
    have hyC : y ∉ C := fun h => hCL y h hyH
    have hxC : x ∉ C := fun h => hCL x h hxH
    have hI9 : I.card = 9 := by
      dsimp only [I]
      rw [card_insert_of_notMem (by simp [hxy, hxC]), card_insert_of_notMem hyC, hC7]
    have hSub : I ∩ H ⊆ {x, y} := by
      intro a ha
      obtain ⟨haI, haH⟩ := mem_inter.mp ha
      rcases mem_insert.mp haI with rfl | haI
      · simp
      rcases mem_insert.mp haI with rfl | haC
      · simp
      · exact (hCL a haC haH).elim
    have hWidth : (I ∩ H).card ≤ 2 := (card_le_card hSub).trans card_le_two
    have hRet : 7 ≤ bareContacts G (I \ H) v := by
      have h := card_le_card (show C ⊆ (I \ H).filter (Bare G v) from fun a ha =>
        mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_insert_of_mem (mem_insert_of_mem ha), hCL a ha⟩,
          (mem_filter.mp ha).2⟩)
      exact hC7.symm.le.trans h
    exact rank_twelve_no_eight_no_nine_seven_near_impossible ctx hH hAlpha hSp hB hNoA hvH hv7
      hI (Or.inl ⟨hI9, hWidth, hRet.trans' (by decide)⟩)
  have hM3 : M.card ≤ 3 := by
    by_contra! hLarge
    obtain ⟨K, hK, hK4⟩ := exists_subset_card_eq (show 4 ≤ M.card by omega)
    exact ctx.fourFree K ⟨hClique.subset (coe_subset.mpr hK), hK4⟩
  have hV : C.filter (G.Adj v) = C := filter_eq_self.mpr (fun a ha => (mem_filter.mp ha).2.1)
  have hMsub : M ⊆ H := filter_subset _ _
  have hvM : v ∉ M := by
    intro h
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < C.card by omega)
    exact (mem_filter.mp h).2 a ha (mem_filter.mp ha).2.1
  let U := H \ M
  have hvU : v ∈ U := mem_sdiff.mpr ⟨hvH, hvM⟩
  have hUCard : U.card ≥ 10 := by
    have h := card_sdiff_of_subset hMsub
    change U.card = H.card - M.card at h
    omega
  have hEach (w : Fin 67) (hw : w ∈ U.erase v) : 1 ≤ (C.filter (G.Adj w)).card := by
    obtain ⟨hwH, hwM⟩ := mem_sdiff.mp (mem_of_mem_erase hw)
    by_contra! h
    apply hwM
    refine mem_filter.mpr ⟨hwH, ?_⟩
    intro a ha hadj
    exact (not_lt_of_ge (card_pos.mpr ⟨a, mem_filter.mpr ⟨ha, hadj⟩⟩)) h
  have hSum := sum_le_sum hEach
  rw [sum_const, smul_eq_mul, mul_one, card_erase_of_mem hvU] at hSum
  have hAdd := sum_erase_add U (fun w => (C.filter (G.Adj w)).card) hvU
  rw [hV, hC7] at hAdd
  have hTotal := sum_le_sum_of_subset_of_nonneg (f := fun w => (C.filter (G.Adj w)).card)
    (show U ⊆ H from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  omega

#print axioms rank_twelve_no_eight_no_nine_seven_low_cut
end Erdos151.Order67
