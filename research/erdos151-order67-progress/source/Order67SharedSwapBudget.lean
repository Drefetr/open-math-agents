import Order67BarePacking
import Order67SaturatedSwapPairs

/-! Two saturated leaf rows can exceed the low excess of a common receiver. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

open Classical in
private theorem two_pairs_inside_receiver {D E R : Finset (Fin n)}
    (pair : Fin n → Finset (Fin n)) (hD : D.card = 3)
    (hSub : ∀ a ∈ D, pair a ⊆ E)
    (hUnique : ∀ z ∈ E, ∃! a : Fin n, a ∈ D ∧ z ∈ pair a)
    (hOutside : (E \ R).card ≤ 1) : 2 ≤ (D.filter fun a => pair a ⊆ R).card := by
  let chosen := D.filter fun a => pair a ⊆ R
  have hWitness {a : Fin n} (ha : a ∈ D \ chosen) : ∃ z ∈ pair a, z ∉ R := by
    by_contra! hAll
    exact (mem_sdiff.mp ha).2 (mem_filter.mpr ⟨(mem_sdiff.mp ha).1, hAll⟩)
  have hBad : (D \ chosen).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    obtain ⟨u, hu, huR⟩ := hWitness ha
    obtain ⟨v, hv, hvR⟩ := hWitness hb
    have huE := hSub a (mem_sdiff.mp ha).1 hu
    have hvE := hSub b (mem_sdiff.mp hb).1 hv
    have huv := Finset.card_le_one.mp hOutside u (mem_sdiff.mpr ⟨huE, huR⟩)
      v (mem_sdiff.mpr ⟨hvE, hvR⟩)
    exact (hUnique u huE).unique ⟨(mem_sdiff.mp ha).1, hu⟩ ⟨(mem_sdiff.mp hb).1, huv.symm ▸ hv⟩
  have hParts := card_sdiff_add_card_eq_card (filter_subset (fun a => pair a ⊆ R) D)
  change (D \ chosen).card + chosen.card = D.card at hParts
  change 2 ≤ chosen.card
  omega

private theorem bare_reverse {a b : Fin n} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm, fun ⟨z, hzb, hza⟩ => h.2 ⟨z, hza, hzb⟩⟩

private theorem covered_discard_three_contacts {H R P : Finset (Fin n)}
    {x a : Fin n} (ha : a ∉ H) (hx : x ∈ R) (hxa : Bare G x a)
    (hP : P.card = 2) (hSub : P ⊆ R) (hxP : x ∉ P) (hInd : G.IsIndepSet R)
    (hGood : ∀ z ∈ P, ∀ l ∉ H, G.Adj z l → Bare G z l)
    (hAdj : ∀ z ∈ P, G.Adj z a) : a ∈ (univ \ H) \ R ∧ 3 ≤ bareContacts G R a := by
  classical
  have haOut : a ∉ R := fun haR => hInd hx haR hxa.1.ne hxa.1
  constructor
  · exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ha⟩, haOut⟩
  have hContact : insert x P ⊆ R.filter (Bare G a) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hzP
    · exact mem_filter.mpr ⟨hx, bare_reverse hxa⟩
    · exact mem_filter.mpr ⟨hSub hzP, bare_reverse (hGood z hzP a ha (hAdj z hzP))⟩
  have hBound := card_le_card hContact
  rw [card_insert_of_notMem hxP, hP] at hBound
  exact hBound

open Classical in
/-- If a receiver chooses two three-swap centers and all but one entrant
at each center, their discarded lows require at least three units of low
excess. Each source charges two lows. Sharing both lows at unit cost
would require the same entrant to appear in two pairs of one source. -/
theorem ordinary_three_swap_sources_exceed_two_low_excess
    {I J K L H R : Finset (Fin n)} {x y : Fin n}
    (hChainX : OrdinaryEnlargementChain G I K 3) (hChainY : OrdinaryEnlargementChain G J L 3)
    (hGainX : (K ∩ H).card = (I ∩ H).card + 2 * 3)
    (hGainY : (L ∩ H).card = (J ∩ H).card + 2 * 3)
    (hOldX : ∀ a ∈ I, Bare G x a) (hOldY : ∀ b ∈ J, Bare G y b)
    (hxOut : x ∉ K) (hyOut : y ∉ L) (hxy : x ≠ y)
    (hRx : x ∈ R) (hRy : y ∈ R) (hInd : G.IsIndepSet R)
    (hGood : ∀ z ∈ R ∩ H, ∀ a ∉ H, G.Adj z a → Bare G z a)
    (hXOutside : ((K \ I) \ R).card ≤ 1) (hYOutside : ((L \ J) \ R).card ≤ 1) :
    3 ≤ ∑ a ∈ (univ \ H) \ R, (bareContacts G R a - 2) := by
  by_contra! hBudget
  obtain ⟨keepX, sizeX, newX⟩ := enlargement_chain_of_full_high_gain hChainX.toEnlargementChain hGainX
  obtain ⟨keepY, sizeY, newY⟩ := enlargement_chain_of_full_high_gain hChainY.toEnlargementChain hGainY
  obtain ⟨pairX, hPairX, hUniqueX⟩ := ordinary_saturated_terminal_pairing hChainX hGainX
  obtain ⟨pairY, hPairY, hUniqueY⟩ := ordinary_saturated_terminal_pairing hChainY hGainY
  let A := (I \ K).filter fun a => pairX a ⊆ R
  let B := (J \ L).filter fun a => pairY a ⊆ R
  have hA : 2 ≤ A.card := two_pairs_inside_receiver pairX sizeX
    (fun a ha => (hPairX a ha).2.1) hUniqueX hXOutside
  have hB : 2 ≤ B.card := two_pairs_inside_receiver pairY sizeY
    (fun a ha => (hPairY a ha).2.1) hUniqueY hYOutside
  have charge {O T : Finset (Fin n)} {z a : Fin n} {pair : Fin n → Finset (Fin n)}
      (hKeep : O ∩ H ⊆ T) (hNew : T \ O ⊆ H)
      (hOld : ∀ b ∈ O, Bare G z b) (hzOut : z ∉ T) (hz : z ∈ R)
      (hPair : ∀ b ∈ O \ T, (pair b).card = 2 ∧ pair b ⊆ T \ O ∧ ∀ u ∈ pair b, G.Adj u b)
      (ha : a ∈ (O \ T).filter fun b => pair b ⊆ R) :
      a ∈ (univ \ H) \ R ∧ 3 ≤ bareContacts G R a := by
    obtain ⟨haGone, haPair⟩ := mem_filter.mp ha
    obtain ⟨haO, haOut⟩ := mem_sdiff.mp haGone
    obtain ⟨hCard, hSub, hAdj⟩ := hPair a haGone
    have haLow : a ∉ H := fun h => haOut (hKeep (mem_inter.mpr ⟨haO, h⟩))
    have hzPair : z ∉ pair a := fun h => hzOut (mem_sdiff.mp (hSub h)).1
    have hPairGood : ∀ u ∈ pair a, ∀ b ∉ H, G.Adj u b → Bare G u b := by
      intro u hu
      exact hGood u (mem_inter.mpr ⟨haPair hu, hNew (hSub hu)⟩)
    exact covered_discard_three_contacts haLow hz (hOld a haO) hCard haPair hzPair hInd hPairGood hAdj
  let U := A ∪ B
  let cost := fun a => bareContacts G R a - 2
  have hCharge (a : Fin n) (ha : a ∈ U) : a ∈ (univ \ H) \ R ∧ 3 ≤ bareContacts G R a := by
    rcases mem_union.mp ha with haA | haB
    · exact charge keepX newX hOldX hxOut hRx hPairX haA
    · exact charge keepY newY hOldY hyOut hRy hPairY haB
  have hCardBound (P : Finset (Fin n)) (hP : P ⊆ U) : P.card ≤ ∑ a ∈ P, cost a := by
    calc
      _ = ∑ _a ∈ P, (1 : ℕ) := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro a ha
        have := (hCharge a (hP ha)).2
        dsimp [cost]
        omega
  have hSumBound := sum_le_sum_of_subset_of_nonneg (f := cost)
    (fun a ha => (hCharge a ha).1) (fun _ _ _ => Nat.zero_le _)
  change (∑ a ∈ (univ \ H) \ R, cost a) < 3 at hBudget
  have hU : U.card ≤ 2 := by
    have := hCardBound U (fun _ ha => ha)
    omega
  have hUCover : 2 ≤ U.card := hA.trans (card_le_card subset_union_left)
  have hAU : A = U := eq_of_subset_of_card_le subset_union_left (by omega)
  have hBU : B = U := eq_of_subset_of_card_le subset_union_right (by omega)
  have hBoth (a : Fin n) (ha : a ∈ A) : y ∈ pairX a := by
    have haU : a ∈ U := hAU ▸ ha
    have haB : a ∈ B := hBU.symm ▸ haU
    have hRest := hCardBound (U.erase a) (erase_subset _ _)
    rw [card_erase_of_mem haU] at hRest
    have hTotal := sum_erase_add U cost haU
    have haCap : bareContacts G R a ≤ 3 := by
      change (∑ b ∈ U.erase a, cost b) + (bareContacts G R a - 2) = (∑ b ∈ U, cost b) at hTotal
      omega
    obtain ⟨haGone, haSub⟩ := mem_filter.mp ha
    obtain ⟨hCard, hSub, hAdj⟩ := hPairX a haGone
    have hxa := hOldX a (mem_sdiff.mp haGone).1
    have hya := hOldY a (mem_sdiff.mp (mem_filter.mp haB).1).1
    have haLow : a ∉ H := (mem_sdiff.mp (mem_sdiff.mp (hCharge a haU).1).1).2
    by_contra hyPair
    have hxPair : x ∉ pairX a := fun h => hxOut (mem_sdiff.mp (hSub h)).1
    have hxIns : x ∉ insert y (pairX a) := by simp [hxy, hxPair]
    have hFour : insert x (insert y (pairX a)) ⊆ R.filter (Bare G a) := by
      intro z hz
      rcases mem_insert.mp hz with rfl | hz
      · exact mem_filter.mpr ⟨hRx, bare_reverse hxa⟩
      rcases mem_insert.mp hz with rfl | hzP
      · exact mem_filter.mpr ⟨hRy, bare_reverse hya⟩
      · have hzHigh : z ∈ R ∩ H := mem_inter.mpr ⟨haSub hzP, newX (hSub hzP)⟩
        exact mem_filter.mpr ⟨haSub hzP, bare_reverse (hGood z hzHigh a haLow (hAdj z hzP))⟩
    have hBound := card_le_card hFour
    rw [card_insert_of_notMem hxIns, card_insert_of_notMem hyPair, hCard] at hBound
    change 4 ≤ bareContacts G R a at hBound
    omega
  have hAtMost : A.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    have haGone := (mem_filter.mp ha).1
    have hbGone := (mem_filter.mp hb).1
    exact (hUniqueX y ((hPairX a haGone).2.1 (hBoth a ha))).unique ⟨haGone, hBoth a ha⟩ ⟨hbGone, hBoth b hb⟩
  omega

end Erdos151.Order67
