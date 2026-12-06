import Order67TwelveAnchorFloor
import Order67BarePacking
import Order67PrivateGroups

/-! An exclusive low-neighbor supply contradiction for an independent twelve-set. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

variable {G : SimpleGraph (Fin 67)}

private theorem reverse_bare {u v : Fin 67} (h : Bare G u v) : Bare G v u :=
  ⟨h.1.symm, fun ⟨w, hwv, hwu⟩ => h.2 ⟨w, hwu, hwv⟩⟩

open Classical in
private theorem selected_exclusive_low_supply
    (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    {I H D F : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hD4 : D.card = 4) (hDS : D ⊆ I ∩ H) (hF : F.card = 16)
    (hSelected : ∀ x ∈ F, ∃ a ∈ D, Bare G a x ∧ ∀ w ∈ H, w ≠ a → ¬Bare G w x) :
    8 ≤ ∑ x ∈ F, bareContacts G (I \ H) x := by
  let X := I \ H
  let P := F.filter fun x => bareContacts G X x = 0
  let Y := F \ P
  have hPrivate (x : Fin 67) (hx : x ∈ P) :
      x ∉ I ∧ ∃ a ∈ D, Bare G a x ∧ ∀ j ∈ I.erase a, ¬ Bare G j x := by
    obtain ⟨hxF, hxZero⟩ := mem_filter.mp hx
    obtain ⟨a, haD, hax, hSole⟩ := hSelected x hxF
    have haI := (mem_inter.mp (hDS haD)).1
    refine ⟨fun hxI => hI haI hxI hax.1.ne hax.1, a, haD, hax, ?_⟩
    intro j hj hjx
    obtain ⟨hja, hjI⟩ := mem_erase.mp hj
    by_cases hjH : j ∈ H
    · exact hSole j hjH hja hjx
    · have hPos : 0 < bareContacts G X x :=
        card_pos.mpr ⟨j, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hjI, hjH⟩, reverse_bare hjx⟩⟩
      omega
  have hIP : Disjoint I P := Finset.disjoint_left.mpr fun x hxI hxP => (hPrivate x hxP).1 hxI
  have hP := bare_private_card_le_anchor_subset (G := G) (I := I) (A := D) (F := P)
    hNo14 hI (hDS.trans inter_subset_left)
    hIP (fun x hx => (hPrivate x hx).2)
  rw [hI12, hD4] at hP
  have hYCard : 8 ≤ Y.card := by
    change 8 ≤ (F \ P).card
    rw [card_sdiff_of_subset (show P ⊆ F from filter_subset _ _), hF]
    omega
  have hY (x : Fin 67) (hx : x ∈ Y) : 1 ≤ bareContacts G X x := by
    by_contra! hSmall
    obtain ⟨hxF, hxP⟩ := mem_sdiff.mp hx
    exact hxP (mem_filter.mpr ⟨hxF, by omega⟩)
  have hSum := sum_le_sum (s := Y) hY
  rw [sum_const, smul_eq_mul, mul_one] at hSum
  have hCover : (∑ v ∈ Y, bareContacts G X v) ≤ ∑ v ∈ F, bareContacts G X v :=
    sum_le_sum_of_subset_of_nonneg (show Y ⊆ F from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  exact hYCard.trans (hSum.trans hCover)

open Classical in
private theorem omitted_exclusive_low_supply
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    {I H F : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hF : F.card = 16) (hFLow : Disjoint F H)
    (hOmitted : ∀ x ∈ F, ∃ a ∈ H \ I, Bare G a x ∧ ∀ w ∈ H, w ≠ a → ¬Bare G w x) :
    13 ≤ (∑ x ∈ F, bareContacts G (I \ H) x) + ∑ w ∈ H \ I, bareContacts G (I \ H) w := by
  let X := I \ H
  let R := residue (G := G) I
  let Z := F \ (X ∪ R)
  let O := H \ I
  let e := (F ∩ X).card
  have hR : R.card ≤ 3 := by
    by_contra! hMany
    obtain ⟨Q, hQ, hQ4⟩ := exists_subset_card_eq (show 4 ≤ R.card from hMany)
    exact hG Q ⟨(residue_clique hNo14 hI hI12).subset (coe_subset.mpr hQ), hQ4⟩
  have hZCard : 13 ≤ Z.card + e := by
    have hSub : F ∩ (X ∪ R) ⊆ (F ∩ X) ∪ R := by
      intro x hx
      obtain ⟨hx₁, hxU⟩ := mem_inter.mp hx
      exact (mem_union.mp hxU).elim (fun hxX => mem_union_left _ (mem_inter.mpr ⟨hx₁, hxX⟩))
        (mem_union_right _)
    have hCount := (card_le_card hSub).trans (card_union_le _ _)
    change _ ≤ e + R.card at hCount
    have hCut := card_sdiff_add_card_inter F (X ∪ R)
    change Z.card + (F ∩ (X ∪ R)).card = F.card at hCut
    omega
  have hZ (x : Fin 67) (hx : x ∈ Z) : 1 ≤ bareContacts G X x := by
    obtain ⟨hx₁, hxOut⟩ := mem_sdiff.mp hx
    have hxH : x ∉ H := fun h => Finset.disjoint_left.mp hFLow hx₁ h
    have hxI : x ∉ I := fun h => hxOut (mem_union_left _ (mem_sdiff.mpr ⟨h, hxH⟩))
    have hxR : x ∉ R := fun h => hxOut (mem_union_right _ h)
    by_contra! hSmall
    obtain ⟨a, haO, hax, hSole⟩ := hOmitted x hx₁
    have hEmpty : bareSupport G I x = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro w hw
      obtain ⟨hwI, hxw⟩ := mem_bareSupport.mp hw
      by_cases hwH : w ∈ H
      · have hNe : w ≠ a := fun h => (mem_sdiff.mp haO).2 (h ▸ hwI)
        exact hSole w hwH hNe (reverse_bare hxw)
      · have hPos : 0 < bareContacts G X x :=
          card_pos.mpr ⟨w, mem_filter.mpr ⟨mem_sdiff.mpr ⟨hwI, hwH⟩, hxw⟩⟩
        omega
    exact hxR (mem_residue.mpr ⟨hxI, hEmpty⟩)
  have hExtra (x : Fin 67) (hx : x ∈ F ∩ X) : 1 ≤ bareContacts G O x := by
    obtain ⟨a, haO, hax, _⟩ := hOmitted x (mem_inter.mp hx).1
    exact card_pos.mpr ⟨a, mem_filter.mpr ⟨haO, reverse_bare hax⟩⟩
  have hCross : e ≤ ∑ w ∈ O, bareContacts G X w := by
    rw [sum_bareContacts_comm (G := G) O X]
    have hLowCount := sum_le_sum (s := F ∩ X) hExtra
    rw [sum_const, smul_eq_mul, mul_one] at hLowCount
    exact hLowCount.trans (sum_le_sum_of_subset_of_nonneg
      (show F ∩ X ⊆ X from inter_subset_right) (fun _ _ _ => Nat.zero_le _))
  have hZSum := sum_le_sum (s := Z) hZ
  rw [sum_const, smul_eq_mul, mul_one] at hZSum
  have hCover : (∑ w ∈ Z, bareContacts G X w) ≤ ∑ w ∈ F, bareContacts G X w :=
    sum_le_sum_of_subset_of_nonneg (show Z ⊆ F from sdiff_subset) (fun _ _ _ => Nat.zero_le _)
  change 13 ≤ (∑ w ∈ F, bareContacts G X w) + ∑ w ∈ O, bareContacts G X w
  omega

open Classical in
/-- Four selected and four omitted highs with sixteen exclusive lows apiece
force more bare incidences than the four selected lows can supply. -/
theorem twelve_exclusive_low_supply_impossible
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    {I H D F₀ F₁ : Finset (Fin 67)} (hI : G.IsIndepSet I) (hI12 : I.card = 12)
    (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hX4 : (I \ H).card = 4) (hD4 : D.card = 4) (hDS : D ⊆ I ∩ H)
    (hF₀ : F₀.card = 16) (hF₁ : F₁.card = 16)
    (hFDis : Disjoint F₀ F₁)
    (hF₀Low : Disjoint F₀ H) (hF₁Low : Disjoint F₁ H)
    (hSelected : ∀ x ∈ F₀, ∃ a ∈ D, Bare G a x ∧ ∀ w ∈ H, w ≠ a → ¬ Bare G w x)
    (hOmitted : ∀ x ∈ F₁, ∃ a ∈ H \ I, Bare G a x ∧ ∀ w ∈ H, w ≠ a → ¬ Bare G w x) :
    False := by
  let X := I \ H
  let O := H \ I
  have hGroups : Disjoint (F₀ ∪ F₁) O := by
    apply Finset.disjoint_left.mpr
    intro x hx hxO
    exact (mem_union.mp hx).elim
      (fun h => Finset.disjoint_left.mp hF₀Low h (mem_sdiff.mp hxO).1)
      (fun h => Finset.disjoint_left.mp hF₁Low h (mem_sdiff.mp hxO).1)
  have hSelectedSum := selected_exclusive_low_supply (G := G) hNo14 hI hI12 hD4 hDS hF₀ hSelected
  have hOmittedSum := omitted_exclusive_low_supply (G := G) hG hNo14 hI hI12 hF₁ hF₁Low hOmitted
  have hUpper := sum_le_sum (s := X) (g := fun _ => 5)
    (fun x hx => hLow x (mem_sdiff.mp hx).2)
  rw [sum_const, smul_eq_mul, show X.card = 4 from hX4] at hUpper
  have hAll : (∑ w ∈ F₀, bareContacts G X w) + (∑ w ∈ F₁, bareContacts G X w) +
      (∑ w ∈ O, bareContacts G X w) ≤ ∑ x ∈ X, bareDegree G x := by
    calc
      _ = ∑ w ∈ (F₀ ∪ F₁) ∪ O, bareContacts G X w := by
        rw [sum_union hGroups, sum_union hFDis]
      _ ≤ ∑ w ∈ univ, bareContacts G X w :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
      _ = _ := sum_bareContacts_comm (G := G) univ X
  change 8 ≤ ∑ x ∈ F₀, bareContacts G X x at hSelectedSum
  change 13 ≤ (∑ x ∈ F₁, bareContacts G X x) + ∑ w ∈ O, bareContacts G X w at hOmittedSum
  omega

#print axioms twelve_exclusive_low_supply_impossible

end Erdos151.Order67
