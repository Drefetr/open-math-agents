import Order67TenAnchorElevenLedger
import Order67TenAnchorTightLinks
import Order67TenAnchorTriangleLinks

/-! At order eleven, only size-three groups can contribute triangle links. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

private theorem indep_two_separated_parts_small {A B : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hDis : Disjoint A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hCross : ∀ x ∈ A, ∀ y ∈ B, ¬ G.Adj x y)
    (hAlpha : ∀ U ⊆ A ∪ B, G.IsIndepSet U → U.card ≤ 2) : A.card + B.card ≤ 6 := by
  classical
  have side (P Q : Finset (Fin 67)) (hPQ : Disjoint P Q) (hQ : Q.Nonempty)
      (hSep : ∀ x ∈ P, ∀ y ∈ Q, ¬ G.Adj x y)
      (hCap : ∀ U ⊆ P ∪ Q, G.IsIndepSet U → U.card ≤ 2) : P.card ≤ 3 := by
    obtain ⟨b, hb⟩ := hQ
    apply card_le_three_of_independent_one hG
    intro U hU hInd
    have hbU : b ∉ U := fun h => Finset.disjoint_left.mp hPQ (hU h) hb
    have h := hCap (insert b U) (insert_subset (mem_union_right _ hb) (hU.trans subset_union_left))
      (indep_insert_of_misses hInd (fun x hx h => hSep x (hU hx) b hb h.symm))
    rw [card_insert_of_notMem hbU] at h
    omega
  have hLeft := side A B hDis hB hCross hAlpha
  have hRight := side B A hDis.symm hA (fun x hx y hy h => hCross y hy x hx h.symm)
    (by simpa [union_comm] using hAlpha)
  omega

open Classical in
theorem ten_anchor_eleven_size_two_misses_triangle {I T : Finset (Fin 67)} {a : Fin 67}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hSize : I.card = 10) (ha : a ∈ I)
    (hR : (residue (G := G) I).card = 11) (hT : T ⊆ residue (G := G) I) (hTCard : T.card = 8)
    (hNoCross : ∀ x ∈ residue (G := G) I \ T, ∀ y ∈ T, ¬ G.Adj x y)
    (hP : (privateGroup (G := G) I a).card = 2)
    (hCost : crossContacts (G := G) I (residue (G := G) I) a ≤ 4) :
    tenAnchorLink (G := G) I a ⊆ T := by
  classical
  let R := residue (G := G) I
  let Z := tenAnchorUntouched G I (privateGroup (G := G) I a)
  let A := Z ∩ T
  let S := R \ T
  let B := Z ∩ S
  have hZS : Z ⊆ R := fun _ h => (mem_tenAnchorUntouched.mp h).1
  have hPartition : A ∪ B = Z := by
    rw [show A = Z ∩ T from rfl, show B = Z ∩ S from rfl, ← inter_union_distrib_left, union_sdiff_of_subset hT]
    exact inter_eq_left.mpr hZS
  have hDis : Disjoint A B := Finset.disjoint_left.mpr fun x hx h =>
    (mem_sdiff.mp (mem_inter.mp h).2).2 (mem_inter.mp hx).2
  have hLarge : 7 ≤ Z.card := by
    have h := ten_anchor_untouched_add_cross (G := G) (I := I) a
    change R.card ≤ Z.card + crossContacts (G := G) I R a at h
    change R.card = 11 at hR
    change crossContacts (G := G) I R a ≤ 4 at hCost
    omega
  have hSizes : A.card + B.card = Z.card := (card_union_of_disjoint hDis).symm.trans (congrArg card hPartition)
  have hS : S.card = 3 := by simp [S, R, card_sdiff_of_subset hT, hR, hTCard]
  have hB : B.card ≤ 3 := (card_le_card inter_subset_right).trans_eq hS
  have hA : A.Nonempty := card_pos.mp (show 0 < A.card by omega)
  have hBEmpty : B = ∅ := by
    by_contra hne
    have hSmall := indep_two_separated_parts_small hG hDis hA (nonempty_iff_ne_empty.mpr hne)
      (fun x hx y hy h => hNoCross y (mem_inter.mp hy).2 x (mem_inter.mp hx).2 h.symm)
      (fun U hU hInd => by
        have hUZ : U ⊆ Z := hPartition ▸ hU
        exact ten_anchor_size_two_untouched_independent_bound hNo14 hI hSize ha hP U hUZ hInd)
    omega
  have hZT : Z ⊆ T := by
    rw [← hPartition, hBEmpty, union_empty]
    exact inter_subset_right
  exact (ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a).trans hZT

noncomputable def triangleAnchors (G : SimpleGraph (Fin 67)) (I S : Finset (Fin 67)) : Finset (Fin 67) := by
  classical
  exact I.filter (fun a => (S.filter (G.Adj a)).Nonempty)

open Classical in
theorem ten_anchor_triangle_anchors_ge_four_without_uniques {I S : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ K, Safe G K → K.card ≤ 13)
    (hI : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 10)
    (hS : S ⊆ residue (G := G) I) (hThree : S.card = 3)
    (hNoBare : ∀ x ∈ S, ∀ y ∈ S, ¬ Bare G x y)
    (hGroup : ∀ a ∈ triangleAnchors G I S, (privateGroup (G := G) I a).card = 3)
    (hUnique : ∀ x ∈ S, (ordinaryNeighbors (G := G) I x).card ≠ 1) :
    4 ≤ (triangleAnchors G I S).card := by
  classical
  let A := triangleAnchors G I S
  let L := fun a => S.filter (G.Adj a)
  have hIin (a : Fin 67) (ha : a ∈ A) : a ∈ I := (mem_filter.mp ha).1
  have hWidth (a : Fin 67) (ha : a ∈ A) : (L a).card ≤ 2 := by
    let q := (ordinaryUnique (G := G) I (residue (G := G) I) a).card
    have hp := hGroup a ha
    have hOcc := ten_anchor_link_independent_budget (J := ∅) hG hNo14 hI hSize (hIin a ha)
      (empty_subset _) (by simp [SimpleGraph.isIndepSet_iff])
    change (∅ : Finset (Fin 67)).card + (privateGroup (G := G) I a).card + q ≤ 4 at hOcc
    simp only [card_empty, zero_add, hp] at hOcc
    have hSub : L a ⊆ tenAnchorLink (G := G) I a := fun _ h =>
      mem_filter.mpr ⟨hS (mem_filter.mp h).1, (mem_filter.mp h).2⟩
    apply (card_le_card hSub).trans
    by_cases hZero : q = 0
    · have h := ten_anchor_link_le_unique_add_two hG hNo14 hI hSize (hIin a ha) (by
        change 3 ≤ (privateGroup (G := G) I a).card + q
        omega)
      change (tenAnchorLink (G := G) I a).card ≤ q + 2 at h
      omega
    · have h := ten_anchor_link_le_unique hG hNo14 hI hSize (hIin a ha) (by
        change 4 ≤ (privateGroup (G := G) I a).card + q
        omega)
      change (tenAnchorLink (G := G) I a).card ≤ q at h
      omega
  refine duplicate_triangle_links_need_four A S L hThree (fun _ _ => filter_subset _ _) ?_ hWidth ?_
  · intro x hx
    have hEq : (A.filter fun a => x ∈ L a) = ordinaryNeighbors (G := G) I x := by
      ext a
      constructor
      · intro h
        obtain ⟨ha, hh⟩ := mem_filter.mp h
        exact mem_ordinaryNeighbors.mpr ⟨hIin a ha, (mem_filter.mp hh).2.symm⟩
      · intro h
        obtain ⟨ha, hAdj⟩ := mem_ordinaryNeighbors.mp h
        have hl : x ∈ L a := mem_filter.mpr ⟨hx, hAdj.symm⟩
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨ha, x, hl⟩, hl⟩
    have hPos : 0 < (ordinaryNeighbors (G := G) I x).card := by
      obtain ⟨a, ha, hAdj⟩ := hLocal.1 x (mem_residue.mp (hS hx)).1
      exact card_pos.mpr ⟨a, mem_ordinaryNeighbors.mpr ⟨ha, hAdj⟩⟩
    have hN := hUnique x hx
    rw [hEq]
    omega
  · intro a ha hPair
    obtain ⟨x, hx, y, hy, hne⟩ := one_lt_card.mp (show 1 < (L a).card by omega)
    have hTouch x (hx : x ∈ L a) : x ∈ tenAnchorUntouched G I (privateGroup (G := G) I a) :=
      ten_anchor_size_three_link_subset_untouched (G := G) (I := I) a
        (mem_filter.mpr ⟨hS (mem_filter.mp hx).1, (mem_filter.mp hx).2⟩)
    obtain ⟨b, hb, hxb, hyb⟩ := (ten_anchor_size_three_untouched_pair hNo14 hI hSize (hIin a ha)
      (hGroup a ha) (hTouch x hx) (hTouch y hy) hne).resolve_left
      (hNoBare x (mem_filter.mp hx).1 y (mem_filter.mp hy).1)
    have hxbL : x ∈ L b := mem_filter.mpr ⟨(mem_filter.mp hx).1, hxb.symm⟩
    have hybL : y ∈ L b := mem_filter.mpr ⟨(mem_filter.mp hy).1, hyb.symm⟩
    have hbA : b ∈ A := mem_filter.mpr ⟨mem_of_mem_erase hb, x, hxbL⟩
    have hCard : ({x, y} : Finset (Fin 67)).card = 2 := by simp [hne]
    have hLa := eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by omega : (L a).card ≤ ({x, y} : Finset (Fin 67)).card)
    have hLb := eq_of_subset_of_card_le (insert_subset hxbL (singleton_subset_iff.mpr hybL))
      (by have := hWidth b hbA; omega : (L b).card ≤ ({x, y} : Finset (Fin 67)).card)
    exact ⟨b, mem_erase.mpr ⟨(mem_erase.mp hb).1, hbA⟩, hLb.symm.trans hLa⟩

end Erdos151.Order67
