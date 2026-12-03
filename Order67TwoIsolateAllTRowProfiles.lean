import Order67TwoIsolateAllTBalance

/-! Row profiles for the balanced all-`T` two-isolate configuration. -/

namespace Erdos151.Order67

open Finset SimpleGraph

open Classical in
/-- If a class has exactly two incidences with `V` and no vertex has more
than one such neighbor, exactly two vertices of the class are attached. -/
theorem all_t_attached_card {n : Nat} (G : SimpleGraph (Fin n))
    (S V : Finset (Fin n))
    (hInc : allTAdjacencyCut G S V = 2)
    (hSingle : ∀ x ∈ S, (V.filter (G.Adj x)).card ≤ 1) :
    (S.filter fun x => (V.filter (G.Adj x)).Nonempty).card = 2 := by
  rw [← hInc]
  unfold allTAdjacencyCut
  calc
    (S.filter fun x => (V.filter (G.Adj x)).Nonempty).card =
        ∑ x ∈ S, if (V.filter (G.Adj x)).Nonempty then (1 : Nat) else 0 := by
      simp [sum_boole]
    _ = ∑ x ∈ S, (V.filter (G.Adj x)).card := by
      apply sum_congr rfl
      intro x hx
      by_cases hh : (V.filter (G.Adj x)).Nonempty
      · have hpos := card_pos.mpr hh
        have hcap := hSingle x hx
        simp [hh, show (V.filter (G.Adj x)).card = 1 by omega]
      · have hz := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp hh)
        simp [hh, hz]

open Classical in
/-- In a row choosing three of four leaves and three opposite-class `T`,
at most one chosen `T` can be attached: both leaves of two such `T` would
have to be the unique omitted leaf, contradicting uniqueness of its mate.
Thus the row chooses both unattached opposite vertices and exactly one
attached vertex. -/
theorem all_t_opposite_row_profile {n : Nat} (G : SimpleGraph (Fin n))
    (V T B attached R : Finset (Fin n))
    (hBT : B ⊆ T) (hAttB : attached ⊆ B)
    (hB : B.card = 4) (hAtt : attached.card = 2) (hV : V.card = 4)
    (hLeafRow : (R ∩ V).card = 3) (hTRow : (R ∩ T).card = 3)
    (hOpposite : R ∩ T ⊆ B) (hInd : G.IsIndepSet R)
    (hAttached : ∀ x ∈ attached, ∃ v ∈ V, G.Adj v x)
    (hUnique : ∀ v ∈ V, (T.filter (G.Adj v)).card = 1) :
    ∃ b ∈ attached, R ∩ B = insert b (B \ attached) := by
  have hVomit : (V \ R).card = 1 := by
    have hh := card_sdiff_add_card_inter V R
    rw [inter_comm V R, hLeafRow, hV] at hh
    omega
  have hSelected : R ∩ B = R ∩ T := by
    ext x
    simp only [mem_inter]
    constructor
    · rintro ⟨hxR, hxB⟩
      exact ⟨hxR, hBT hxB⟩
    · intro hx
      exact ⟨hx.1, hOpposite (mem_inter.mpr hx)⟩
  have hSelectedCard : (R ∩ B).card = 3 := by rw [hSelected, hTRow]
  have hAtMostOne : (R ∩ attached).card ≤ 1 := by
    apply card_le_one.mpr
    intro x hx y hy
    obtain ⟨hxR, hxA⟩ := mem_inter.mp hx
    obtain ⟨hyR, hyA⟩ := mem_inter.mp hy
    obtain ⟨u, huV, hux⟩ := hAttached x hxA
    obtain ⟨v, hvV, hvy⟩ := hAttached y hyA
    have huNot : u ∉ R := fun huR => hInd huR hxR hux.ne hux
    have hvNot : v ∉ R := fun hvR => hInd hvR hyR hvy.ne hvy
    have huOmit : u ∈ V \ R := mem_sdiff.mpr ⟨huV, huNot⟩
    have hvOmit : v ∈ V \ R := mem_sdiff.mpr ⟨hvV, hvNot⟩
    have huv : u = v := (card_le_one.mp (by omega : (V \ R).card ≤ 1)) u huOmit v hvOmit
    subst v
    have hxT : x ∈ T := hBT (hAttB hxA)
    have hyT : y ∈ T := hBT (hAttB hyA)
    have hxMem : x ∈ T.filter (G.Adj u) := mem_filter.mpr ⟨hxT, hux⟩
    have hyMem : y ∈ T.filter (G.Adj u) := mem_filter.mpr ⟨hyT, hvy⟩
    exact (card_le_one.mp (by rw [hUnique u huV])) x hxMem y hyMem
  have hOutsideCard : (B \ attached).card = 2 := by
    have hh := card_sdiff_add_card_eq_card hAttB
    omega
  have hRpart : R ∩ B = (R ∩ attached) ∪ (R ∩ (B \ attached)) := by
    ext x
    simp only [mem_inter, mem_union, mem_sdiff]
    constructor
    · rintro ⟨hxR, hxB⟩
      by_cases hxA : x ∈ attached
      · exact Or.inl ⟨hxR, hxA⟩
      · exact Or.inr ⟨hxR, hxB, hxA⟩
    · rintro (⟨hxR, hxA⟩ | ⟨hxR, hxB, _⟩)
      · exact ⟨hxR, hAttB hxA⟩
      · exact ⟨hxR, hxB⟩
  have hPartDisjoint : Disjoint (R ∩ attached) (R ∩ (B \ attached)) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (mem_sdiff.mp (mem_inter.mp hy).2).2 (mem_inter.mp hx).2
  have hPartCard := congrArg Finset.card hRpart
  rw [card_union_of_disjoint hPartDisjoint, hSelectedCard] at hPartCard
  have hOtherLe : (R ∩ (B \ attached)).card ≤ (B \ attached).card :=
    card_le_card inter_subset_right
  have hOne : (R ∩ attached).card = 1 := by omega
  have hOtherExact : (R ∩ (B \ attached)).card = (B \ attached).card := by omega
  obtain ⟨b, hb⟩ := card_eq_one.mp hOne
  have hbSelected : b ∈ R ∩ attached := by rw [hb]; simp
  have hOthers : R ∩ (B \ attached) = B \ attached :=
    eq_of_subset_of_card_le inter_subset_right (by omega)
  refine ⟨b, (mem_inter.mp hbSelected).2, ?_⟩
  rw [hRpart, hb, hOthers]
  simp

end Erdos151.Order67
