import Order67MaskPresenceBatch

/-! Capacity consequences of intersecting bare-high masks on physical lows. -/

namespace Erdos151.Order67

open Finset SimpleGraph

variable {n : Nat} {G : SimpleGraph (Fin n)}

private theorem bare_reverse_for_mask {x y : Fin n} (h : Bare G x y) : Bare G y x := by
  refine ⟨h.1.symm, ?_⟩
  rintro ⟨z, hzy, hzx⟩
  exact h.2 ⟨z, hzx, hzy⟩

/-- Ordinary adjacent vertices have disjoint bare-high masks. -/
theorem disjoint_bare_high_masks_of_adj {a b : Fin n} {H : Finset (Fin n)}
    (hAdj : G.Adj a b) : Disjoint (bareHighMask G H a) (bareHighMask G H b) := by
  apply Finset.disjoint_left.mpr
  intro v hvA hvB
  have ha := (mem_bareHighMask.mp hvA).2
  have hb := (mem_bareHighMask.mp hvB).2
  exact ha.2 ⟨b, hAdj.symm, hb.1⟩

/-- If every two distinct lows have a common bare high neighbor, then the
lows form an ordinary independent set. A common bare high forbids an
ordinary edge between its two lows. -/
theorem independent_of_intersecting_bare_high_masks {L H : Finset (Fin n)}
    (hIntersect : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ →
      ∃ v ∈ bareHighMask G H l₁, v ∈ bareHighMask G H l₂) :
    G.IsIndepSet L := by
  intro l₁ hl₁ l₂ hl₂ hne hadj
  obtain ⟨v, hv₁, hv₂⟩ := hIntersect l₁ hl₁ l₂ hl₂ hne
  exact Finset.disjoint_left.mp (disjoint_bare_high_masks_of_adj hadj) hv₁ hv₂

/-- An intersecting family of actual bare-high masks has size at most the
ordinary independence bound for lows. -/
theorem intersecting_bare_low_masks_card_le {L H : Finset (Fin n)}
    (hLlow : L ⊆ univ \ H)
    (hIntersect : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ →
      ∃ v ∈ bareHighMask G H l₁, v ∈ bareHighMask G H l₂)
    (hAlphaLow : ∀ S : Finset (Fin n), S ⊆ univ \ H → G.IsIndepSet S → S.card ≤ 8) :
    L.card ≤ 8 :=
  hAlphaLow L hLlow (independent_of_intersecting_bare_high_masks hIntersect)

/-- The low set from an intersecting mask family can be joined to an
independent set of pure highs when none of those highs appears in a low's
bare mask. -/
theorem intersecting_low_masks_join_pure_highs_card_le {L H S : Finset (Fin n)}
    (hLlow : L ⊆ univ \ H) (hShigh : S ⊆ H)
    (hIntersect : ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ →
      ∃ v ∈ bareHighMask G H l₁, v ∈ bareHighMask G H l₂)
    (hSInd : G.IsIndepSet S)
    (hPure : ∀ v ∈ S, ∀ z, G.Adj v z → Bare G v z)
    (hMasksAvoidS : ∀ l ∈ L, Disjoint (bareHighMask G H l) S)
    (hAlpha : ∀ K : Finset (Fin n), G.IsIndepSet K → K.card ≤ 12) :
    S.card + L.card ≤ 12 := by
  have hLInd : G.IsIndepSet L := independent_of_intersecting_bare_high_masks hIntersect
  have hCross : ∀ s ∈ S, ∀ l ∈ L, ¬ G.Adj s l := by
    intro s hs l hl hadj
    have hBare := hPure s hs l hadj
    have hBareRev := bare_reverse_for_mask hBare
    have hInMask : s ∈ bareHighMask G H l := mem_bareHighMask.mpr ⟨hShigh hs, hBareRev⟩
    exact (Finset.disjoint_left.mp (hMasksAvoidS l hl)) hInMask hs
  have hUnionInd : G.IsIndepSet (S ∪ L) := by
    intro x hx y hy hne hadj
    change x ∈ (S : Set (Fin n)) ∪ (L : Set (Fin n)) at hx
    change y ∈ (S : Set (Fin n)) ∪ (L : Set (Fin n)) at hy
    rcases (Set.mem_union x (S : Set (Fin n)) (L : Set (Fin n))).mp hx with hxS | hxL <;>
      rcases (Set.mem_union y (S : Set (Fin n)) (L : Set (Fin n))).mp hy with hyS | hyL
    · exact hSInd hxS hyS hne hadj
    · exact hCross x (by simpa using hxS) y (by simpa using hyL) hadj
    · exact hCross y (by simpa using hyS) x (by simpa using hxL) hadj.symm
    · exact hLInd hxL hyL hne hadj
  have hDis : Disjoint S L := by
    apply Finset.disjoint_left.mpr
    intro v hvS hvL
    have hvH := hShigh hvS
    have hvLow := hLlow hvL
    exact (mem_sdiff.mp hvLow).2 hvH
  have hCard : (S ∪ L).card = S.card + L.card := card_union_of_disjoint hDis
  have hBound := hAlpha (S ∪ L) (by simpa using hUnionInd)
  omega

/-- Any two subsets of a three-element high set, each meeting it in at least
two vertices, intersect. -/
theorem two_of_three_subsets_intersect {A B C : Finset (Fin n)}
    (hC : C.card = 3) (hASub : A ⊆ C) (hBSub : B ⊆ C)
    (hACard : 2 ≤ A.card) (hBCard : 2 ≤ B.card) :
    ∃ v ∈ A, v ∈ B := by
  by_contra hNo
  have hDis : Disjoint A B := disjoint_left.mpr (by
    intro v hvA hvB
    exact hNo ⟨v, hvA, hvB⟩)
  have hUnionSub : A ∪ B ⊆ C := union_subset hASub hBSub
  have hUnionCard : (A ∪ B).card = A.card + B.card := card_union_of_disjoint hDis
  have hUpper := card_le_card hUnionSub
  omega

/-- Majority incidence into a fixed triple of highs guarantees pairwise
intersection of the actual low masks. -/
theorem majority_three_high_bare_masks_intersect {L H C : Finset (Fin n)}
    (hC : C.card = 3)
    (hMajority : ∀ l ∈ L, 2 ≤ (bareHighMask G H l ∩ C).card) :
    ∀ l₁ ∈ L, ∀ l₂ ∈ L, l₁ ≠ l₂ →
      ∃ v ∈ bareHighMask G H l₁, v ∈ bareHighMask G H l₂ := by
  intro l₁ hl₁ l₂ hl₂ hne
  have h1Sub : bareHighMask G H l₁ ∩ C ⊆ C := inter_subset_right
  have h2Sub : bareHighMask G H l₂ ∩ C ⊆ C := inter_subset_right
  obtain ⟨v, hv1, hv2⟩ := two_of_three_subsets_intersect hC h1Sub h2Sub
    (hMajority l₁ hl₁) (hMajority l₂ hl₂)
  exact ⟨v, (mem_inter.mp hv1).1, (mem_inter.mp hv2).1⟩

/-- The majority special case inherits the independent-low capacity. -/
theorem majority_three_high_bare_low_card_le {L H C : Finset (Fin n)}
    (hLlow : L ⊆ univ \ H)
    (hC : C.card = 3)
    (hMajority : ∀ l ∈ L, 2 ≤ (bareHighMask G H l ∩ C).card)
    (hAlphaLow : ∀ S : Finset (Fin n), S ⊆ univ \ H → G.IsIndepSet S → S.card ≤ 8) :
    L.card ≤ 8 :=
  intersecting_bare_low_masks_card_le hLlow (majority_three_high_bare_masks_intersect hC hMajority)
    hAlphaLow

end Erdos151.Order67
