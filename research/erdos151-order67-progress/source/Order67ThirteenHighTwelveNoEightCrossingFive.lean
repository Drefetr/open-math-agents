import Order67ThirteenHighTwelveNoEightCrossingCounts

/-! Two five-A terminal supports impose incompatible high crossing degrees. -/
namespace Erdos151.Order67.RankTwelveCrossing

open Finset SimpleGraph

open Classical in
theorem five_support_columns
    {G : SimpleGraph (Fin 67)} {H S : Finset (Fin 67)} {p : Fin 67}
    (hH : H.card = 13) (hSH : S ⊆ H) (hpH : p ∈ H) (hpS : p ∉ S)
    (hS5 : S.card = 5) (hp5 : bareContacts G H p = 5)
    (hSDeg : ∀ a ∈ S, bareContacts G H a = 2)
    (hInd : G.IsIndepSet (↑(insert p S : Finset _) : Set _))
    (hLower : ∀ v ∈ H \ insert p S, 2 ≤ bareContacts G (insert p S) v) :
    ∃ q ∈ H \ insert p S, bareContacts G (insert p S) q = 3 ∧
      ∀ v ∈ (H \ insert p S).erase q, bareContacts G (insert p S) v = 2 := by
  let X := insert p S
  have hXH : X ⊆ H := insert_subset hpH hSH
  have hOut : (H \ X).card = 7 := by
    rw [card_sdiff_of_subset hXH, hH]
    dsimp only [X]
    rw [card_insert_of_notMem hpS, hS5]
  have hSum : (∑ v ∈ H \ X, bareContacts G X v) = 15 := by
    rw [sum_outside_contacts (X := X) hInd]
    dsimp only [X]
    rw [sum_insert hpS, hp5]
    have hs : (∑ v ∈ S, bareContacts G H v) = ∑ _v ∈ S, (2 : ℕ) := sum_congr rfl hSDeg
    simp [hs, hS5]
  obtain ⟨q, hq, hq3⟩ := column_exists_three (show 2 * (H \ X).card <
      ∑ v ∈ H \ X, bareContacts G X v by omega)
  obtain ⟨hqLe, hOther⟩ := column_cap (U := H \ X) (f := bareContacts G X) hLower (by omega) hq
  exact ⟨q, hq, Nat.le_antisymm hqLe hq3, hOther hq3⟩

open Classical in
private theorem not_adj_of_three_columns
    {G : SimpleGraph (Fin 67)} {H A S T : Finset (Fin 67)} {p q : Fin 67}
    (hAH : A ⊆ H) (hSA : S ⊆ A) (hADeg : ∀ a ∈ A, bareContacts G H a = 2)
    (hTH : T ⊆ H) (hqT : q ∈ T) (hIndT : G.IsIndepSet T)
    (hXLower : ∀ v ∈ H \ insert p S, 2 ≤ bareContacts G (insert p S) v)
    (hTLower : ∀ v ∈ H \ T, 2 ≤ bareContacts G T v)
    (hTUnique : ∃ u ∈ H \ T, ∀ v ∈ (H \ T).erase u, bareContacts G T v = 2)
    (hqX : q ∉ insert p S) (hq3 : bareContacts G (insert p S) q = 3)
    (hq5 : bareContacts G H q = 5) (hpH : p ∈ H) : ¬ Bare G p q := by
  intro hpq
  let X := insert p S
  let N := (H \ X).filter (Bare G q)
  have hXH : X ⊆ H := insert_subset hpH (hSA.trans hAH)
  have hN2 : N.card = 2 := by
    have hh := bareContacts_partition (G := G) (I := H) (H := X) q
    rw [inter_eq_right.mpr hXH, hq3, hq5] at hh
    change bareContacts G (H \ X) q = 2
    omega
  obtain ⟨u, hu, hUnique⟩ := hTUnique
  have hForce (v : Fin 67) (hv : v ∈ N) : v = u := by
    obtain ⟨hvOut, hqv⟩ := mem_filter.mp hv
    have hvH := (mem_sdiff.mp hvOut).1
    have hvT : v ∉ T := fun h => hIndT hqT h hqv.1.ne hqv.1
    have hvp : ¬ Bare G v p := fun h => hpq.2 ⟨v, h.1, hqv.1.symm⟩
    let F := X.filter (Bare G v)
    have hF2 : 2 ≤ F.card := hXLower v hvOut
    have hqF : q ∉ F := fun h => hqX (mem_filter.mp h).1
    have hSub : insert q F ⊆ T.filter (Bare G v) := by
      intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_filter.mpr ⟨hqT, flipBare hqv⟩
      · obtain ⟨haX, hva⟩ := mem_filter.mp ha
        rcases mem_insert.mp haX with rfl | haS
        · exact (hvp hva).elim
        · have haT : a ∈ T := by
            by_contra h
            exact hvT (omitted_a_neighbor_mem hTH hTLower hAH hADeg (hSA haS) h hvH (flipBare hva))
          exact mem_filter.mpr ⟨haT, hva⟩
    have hCount := card_le_card hSub
    rw [card_insert_of_notMem hqF] at hCount
    change F.card + 1 ≤ bareContacts G T v at hCount
    by_contra h
    have hEq := hUnique v (mem_erase.mpr ⟨h, mem_sdiff.mpr ⟨hvH, hvT⟩⟩)
    omega
  have hNsub : N ⊆ {u} := fun v hv => mem_singleton.mpr (hForce v hv)
  have hCard := card_le_card hNsub
  simp [hN2] at hCard

open Classical in
theorem five_supports_impossible
    {G : SimpleGraph (Fin 67)} {H A S V : Finset (Fin 67)} {p q : Fin 67}
    (hH : H.card = 13) (hAH : A ⊆ H) (hA8 : A.card ≤ 8)
    (hSA : S ⊆ A) (hVA : V ⊆ A) (hS5 : S.card = 5) (hV5 : V.card = 5)
    (hpH : p ∈ H) (hqH : q ∈ H) (hpA : p ∉ A) (hqA : q ∉ A) (hpq : p ≠ q)
    (hp5 : bareContacts G H p = 5) (hq5 : bareContacts G H q = 5)
    (hADeg : ∀ a ∈ A, bareContacts G H a = 2)
    (hXInd : G.IsIndepSet (↑(insert p S : Finset _) : Set _))
    (hTInd : G.IsIndepSet (↑(insert q V : Finset _) : Set _))
    (hXLower : ∀ v ∈ H \ insert p S, 2 ≤ bareContacts G (insert p S) v)
    (hTLower : ∀ v ∈ H \ insert q V, 2 ≤ bareContacts G (insert q V) v)
    (hq3 : bareContacts G (insert p S) q = 3)
    (hActive : ∀ v ∈ H \ (insert p S ∪ A), (∃ a ∈ S, Bare G v a) →
      3 ≤ bareContacts G H v) : False := by
  let X := insert p S
  let T := insert q V
  let R := H \ (insert p (insert q A))
  have hpS : p ∉ S := fun h => hpA (hSA h)
  have hqV : q ∉ V := fun h => hqA (hVA h)
  have hXH : X ⊆ H := insert_subset hpH (hSA.trans hAH)
  have hTH : T ⊆ H := insert_subset hqH (hVA.trans hAH)
  have hqX : q ∉ X := by simp [X, hpq.symm, show q ∉ S from fun h => hqA (hSA h)]
  have hpT : p ∉ T := by simp [T, hpq, show p ∉ V from fun h => hpA (hVA h)]
  have hX6 : X.card = 6 := by
    dsimp only [X]
    rw [card_insert_of_notMem hpS, hS5]
  change bareContacts G X q = 3 at hq3
  obtain ⟨u, hu, _, huUnique⟩ :=
    five_support_columns hH (hVA.trans hAH) hqH hqV hV5 hq5
      (fun a ha => hADeg a (hVA ha)) hTInd hTLower
  have hpqBare : ¬ Bare G p q :=
    not_adj_of_three_columns hAH hSA hADeg hTH (mem_insert_self _ _) hTInd
      hXLower hTLower ⟨u, hu, huUnique⟩ hqX hq3 hq5 hpH
  have hOverlap : (X ∩ T).card ≤ 2 := by
    have hSub : X.filter (Bare G q) ⊆ (X \ T).erase p := by
      intro v hv
      obtain ⟨hvX, hqv⟩ := mem_filter.mp hv
      have hqT : q ∈ T := mem_insert_self _ _
      exact mem_erase.mpr ⟨fun h => hpqBare (h ▸ flipBare hqv),
        mem_sdiff.mpr ⟨hvX, fun hvT => hTInd hqT hvT hqv.1.ne hqv.1⟩⟩
    have hc := card_le_card hSub
    change bareContacts G X q ≤ _ at hc
    have hpXT : p ∈ X \ T := mem_sdiff.mpr ⟨mem_insert_self _ _, hpT⟩
    rw [card_erase_of_mem hpXT, hq3] at hc
    have hSplit := card_sdiff_add_card_inter X T
    omega
  have hR3 : 3 ≤ R.card := by
    have hSub : insert p (insert q A) ⊆ H := insert_subset hpH (insert_subset hqH hAH)
    dsimp only [R]
    rw [card_sdiff_of_subset hSub, hH, card_insert_of_notMem (by simp [hpq, hpA]),
      card_insert_of_notMem hqA]
    omega
  have hRInfo (v : Fin 67) (hv : v ∈ R) :
      v ∈ H ∧ v ≠ p ∧ v ≠ q ∧ v ∉ A := by
    simpa [R] using hv
  have hRCols (v : Fin 67) (hv : v ∈ R) : bareContacts G X v = 2 := by
    obtain ⟨hvH, hvp, hvq, hvA⟩ := hRInfo v hv
    have hvX : v ∉ X := by simp [X, hvp, show v ∉ S from fun h => hvA (hSA h)]
    have hOut : (H \ X).card = 7 := by rw [card_sdiff_of_subset hXH, hH, hX6]
    have hSum : (∑ v ∈ H \ X, bareContacts G X v) = 15 := by
      rw [sum_outside_contacts (X := X) hXInd]
      dsimp only [X]
      rw [sum_insert hpS, hp5]
      have hSumS : (∑ a ∈ S, bareContacts G H a) = ∑ _a ∈ S, (2 : ℕ) :=
        sum_congr rfl fun a ha => hADeg a (hSA ha)
      simp [hSumS, hS5]
    have hCap := (column_cap (U := H \ X) (f := bareContacts G X)
      hXLower (by omega) (mem_sdiff.mpr ⟨hqH, hqX⟩)).2
    exact hCap (by omega) v (mem_erase.mpr ⟨hvq, mem_sdiff.mpr ⟨hvH, hvX⟩⟩)
  let Pool := insert p (X ∩ T)
  have hPool : Pool.card ≤ 3 := (card_insert_le _ _).trans (by omega)
  have hIntoPool (r : Fin 67) (hr : r ∈ R) : X.filter (Bare G r) ⊆ Pool := by
    obtain ⟨hrH, _, hrq, hrA⟩ := hRInfo r hr
    have hrT : r ∉ T := by simp [T, hrq, show r ∉ V from fun h => hrA (hVA h)]
    intro a ha
    obtain ⟨haX, hra⟩ := mem_filter.mp ha
    rcases mem_insert.mp haX with rfl | haS
    · exact mem_insert_self _ _
    have haT : a ∈ T := by
      by_contra h
      exact hrT (omitted_a_neighbor_mem hTH hTLower hAH hADeg (hSA haS) h hrH (flipBare hra))
    exact mem_insert_of_mem (mem_inter.mpr ⟨haX, haT⟩)
  have hRInd (r : Fin 67) (hr : r ∈ R) (s : Fin 67) (hs : s ∈ R) : ¬ Bare G r s := by
    let L := X.filter (Bare G r)
    let U := X.filter (Bare G s)
    have hL : L.card = 2 := hRCols r hr
    have hU : U.card = 2 := hRCols s hs
    have hUnion := card_le_card (union_subset (hIntoPool r hr) (hIntoPool s hs))
    change (L ∪ U).card ≤ Pool.card at hUnion
    have hCards := card_union_add_card_inter L U
    obtain ⟨a, ha⟩ := card_pos.mp (show 0 < (L ∩ U).card by omega)
    obtain ⟨haL, haU⟩ := mem_inter.mp ha
    exact fun hrs => hrs.2 ⟨a, (mem_filter.mp haL).2.1.symm, (mem_filter.mp haU).2.1.symm⟩
  have hqOut : bareContacts G (H \ X) q = 2 := by
    have h := bareContacts_partition (G := G) (I := H) (H := X) q
    rw [inter_eq_right.mpr hXH, hq3, hq5] at h
    omega
  have hPick : ∃ r ∈ R, ¬ Bare G q r := by
    by_contra! h
    have hs : R ⊆ (H \ X).filter (Bare G q) := by
      intro v hv
      obtain ⟨hvH, hvp, _, hvA⟩ := hRInfo v hv
      have hvX : v ∉ X := by simp [X, hvp, show v ∉ S from fun h => hvA (hSA h)]
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨hvH, hvX⟩, h v hv⟩
    have hc := card_le_card hs
    change R.card ≤ bareContacts G (H \ X) q at hc
    omega
  obtain ⟨r, hr, hqr⟩ := hPick
  obtain ⟨hrH, hrp, _, hrA⟩ := hRInfo r hr
  have hrX : r ∉ X := by simp [X, hrp, show r ∉ S from fun h => hrA (hSA h)]
  have hDeg : bareContacts G H r = 2 := by
    have he : H.filter (Bare G r) = X.filter (Bare G r) := by
      refine Subset.antisymm ?_ (filter_subset_filter _ hXH)
      intro a ha
      obtain ⟨haH, hra⟩ := mem_filter.mp ha
      refine mem_filter.mpr ⟨?_, hra⟩
      by_contra haX
      have haq : a ≠ q := fun h => hqr (h ▸ flipBare hra)
      have hap : a ≠ p := fun h => haX (h ▸ mem_insert_self _ _)
      have haA : a ∉ A := fun h =>
        hrX (omitted_a_neighbor_mem hXH hXLower hAH hADeg h haX hrH (flipBare hra))
      have haR : a ∈ R := by simp [R, haH, hap, haq, haA]
      exact hRInd r hr a haR hra
    simpa only [bareContacts, he] using hRCols r hr
  have hMeet : ∃ a ∈ S, Bare G r a := by
    by_contra! h
    have hs : X.filter (Bare G r) ⊆ {p} := by
      intro a ha
      obtain ⟨haX, hra⟩ := mem_filter.mp ha
      rcases mem_insert.mp haX with rfl | haS
      · exact mem_singleton_self _
      · exact (h a haS hra).elim
    have hc := card_le_card hs
    change bareContacts G X r ≤ _ at hc
    simp [hRCols r hr] at hc
  have hrOut : r ∈ H \ (X ∪ A) := by simp [hrH, hrX, hrA]
  have := hActive r hrOut hMeet
  omega

#print axioms five_support_columns
#print axioms five_supports_impossible
end Erdos151.Order67.RankTwelveCrossing
