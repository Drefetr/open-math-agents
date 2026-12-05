import Order67ElevenAnchorUniqueCaps
import ElevenAnchorLastExchange

/-! Two size-one private groups cannot be the only unsaturated groups at residue order five. -/
namespace Erdos151.Order67

open Finset SimpleGraph TwelveAnchorFloor

open Classical in
private theorem unique_complement_at_two {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    {a b : Fin 67} (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b) (hLocal : OrdinaryLocal G I)
    (hOnly : ∀ x ∈ residue (G := G) I, ∀ t ∈ I, G.Adj x t → t = a ∨ t = b) :
    ordinaryUnique (G := G) I (residue (G := G) I) a =
      residue (G := G) I \ tenAnchorLink (G := G) I b := by
  classical
  ext x
  constructor
  · intro hx
    obtain ⟨hxR, hEq⟩ := mem_filter.mp hx
    refine mem_sdiff.mpr ⟨hxR, ?_⟩
    intro hxb
    have hbn : b ∈ ordinaryNeighbors (G := G) I x :=
      mem_ordinaryNeighbors.mpr ⟨hb, (mem_filter.mp hxb).2.symm⟩
    exact hab.symm (by simpa only [hEq, mem_singleton] using hbn)
  · intro hx
    obtain ⟨hxR, hxB⟩ := mem_sdiff.mp hx
    have hAlone (t : Fin 67) (ht : t ∈ I) (hxt : G.Adj x t) : t = a := by
      refine (hOnly x hxR t ht hxt).resolve_right ?_
      rintro rfl
      exact hxB (mem_filter.mpr ⟨hxR, hxt.symm⟩)
    obtain ⟨t, ht, hxt⟩ := hLocal.1 x (mem_residue.mp hxR).1
    have hta := hAlone t ht hxt
    subst t
    refine mem_filter.mpr ⟨hxR, ?_⟩
    ext t
    simp only [mem_ordinaryNeighbors, mem_singleton]
    exact ⟨fun ⟨ht, hxt⟩ => hAlone t ht hxt, fun h => h.symm ▸ ⟨ha, hxt⟩⟩

open Classical in
theorem eleven_anchor_two_active_ones_impossible
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)} {a b : Fin 67}
    (hG : G.CliqueFree 4) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hi : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hFive : (residue (G := G) I).card = 5)
    (ha : a ∈ I) (hb : b ∈ I) (hab : a ≠ b)
    (hOneA : (privateGroup (G := G) I a).card = 1)
    (hOneB : (privateGroup (G := G) I b).card = 1)
    (hOnly : ∀ x ∈ residue (G := G) I, ∀ t ∈ I, G.Adj x t → t = a ∨ t = b) : False := by
  classical
  let R := residue (G := G) I
  let L := tenAnchorLink (G := G) I
  let U := ordinaryUnique (G := G) I R
  let C := L a ∩ L b
  have hUa : U a = R \ L b := unique_complement_at_two ha hb hab hLocal hOnly
  have hUb : U b = R \ L a := unique_complement_at_two hb ha hab.symm hLocal
    (fun x hx t ht hxt => (hOnly x hx t ht hxt).symm)
  have hcA : C ⊆ L a \ U a := by
    intro x hx
    rw [hUa]
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).1, fun h => (mem_sdiff.mp h).2 (mem_inter.mp hx).2⟩
  have hcB : C ⊆ L b \ U b := by
    intro x hx
    rw [hUb]
    exact mem_sdiff.mpr ⟨(mem_inter.mp hx).2, fun h => (mem_sdiff.mp h).2 (mem_inter.mp hx).1⟩
  have hCover : R ⊆ (U a ∪ U b) ∪ C := by
    intro x hx
    by_cases hxa : x ∈ L a
    · by_cases hxb : x ∈ L b
      · exact mem_union_right _ (mem_inter.mpr ⟨hxa, hxb⟩)
      · apply mem_union_left
        apply mem_union_left
        rw [hUa]
        exact mem_sdiff.mpr ⟨hx, hxb⟩
    · apply mem_union_left
      apply mem_union_right
      rw [hUb]
      exact mem_sdiff.mpr ⟨hx, hxa⟩
  have hTotal : 5 ≤ (U a).card + (U b).card + C.card := calc
    5 = R.card := hFive.symm
    _ ≤ ((U a ∪ U b) ∪ C).card := card_le_card hCover
    _ ≤ (U a ∪ U b).card + C.card := card_union_le _ _
    _ ≤ _ := Nat.add_le_add_right (card_union_le _ _) _
  have hCa : (U a).card ≤ 2 := eleven_anchor_unique_le_two hG hLocal ha
  have hCb : (U b).card ≤ 2 := eleven_anchor_unique_le_two hG hLocal hb
  obtain ⟨v, hv⟩ := card_pos.mp (show 0 < C.card by omega)
  have budget (t : Fin 67) (ht : t ∈ I) (hp : (privateGroup (G := G) I t).card = 1)
      (hC : C ⊆ L t \ U t) (J : Finset (Fin 67)) (hJ : J ⊆ C) (hInd : G.IsIndepSet J) :
      J.card + 1 + (U t).card ≤ 3 := by
    have h := eleven_anchor_link_unique_budget hG hNo hi hSize ht (hJ.trans hC) hInd
    rwa [hp] at h
  have hSingle : G.IsIndepSet ({v} : Finset (Fin 67)) := by simp
  have hJv : ({v} : Finset (Fin 67)) ⊆ C := singleton_subset_iff.mpr hv
  have ha' := budget a ha hOneA hcA {v} hJv hSingle
  have hb' := budget b hb hOneB hcB {v} hJv hSingle
  simp only [card_singleton] at ha' hb'
  have hLarge : 3 ≤ C.card := by omega
  have hPair : ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra! h
    obtain ⟨T, hTC, hCard⟩ := exists_subset_card_eq hLarge
    have hTri : G.IsNClique 3 T := ⟨by
      intro x hx y hy hne
      exact h x (hTC hx) y (hTC hy) hne, hCard⟩
    exact (ten_anchor_link_triangle_free (G := G) (I := I) (a := a) hG)
      (coe_subset.mpr (hTC.trans (hcA.trans sdiff_subset))) hTri
  obtain ⟨x, hx, y, hy, hxy, hMiss⟩ := hPair
  have hJxy : ({x,y} : Finset (Fin 67)) ⊆ C := insert_subset hx (singleton_subset_iff.mpr hy)
  have hInd : G.IsIndepSet ({x,y} : Finset (Fin 67)) := by
    intro u hu w hw _ hEdge
    simp only [mem_coe, mem_insert, mem_singleton] at hu hw
    rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
    · exact G.irrefl hEdge
    · exact hMiss hEdge
    · exact hMiss hEdge.symm
    · exact G.irrefl hEdge
  have hb0 := budget b hb hOneB hcB {x,y} hJxy hInd
  simp only [card_pair hxy] at hb0
  have hEmpty : U b = ∅ := card_eq_zero.mp (by omega)
  have hCommon (w : Fin 67) (hw : w ∈ R) : G.Adj a w := by
    have hIn : w ∈ L a := by
      by_contra hNot
      have hu : w ∈ U b := hUb.symm ▸ mem_sdiff.mpr ⟨hw, hNot⟩
      simp [hEmpty] at hu
    exact (mem_filter.mp hIn).2
  have hTriFree (u : Fin 67) (hu : u ∈ R) (w : Fin 67) (hw : w ∈ R)
      (z : Fin 67) (hz : z ∈ R) : ¬ (G.Adj u w ∧ G.Adj u z ∧ G.Adj w z) := by
    rintro ⟨huw, huz, hwz⟩
    have tri : G.IsNClique 3 ({u,w,z} : Finset (Fin 67)) := is3Clique_iff.mpr ⟨u,w,z,huw,huz,hwz,rfl⟩
    apply (ten_anchor_link_triangle_free (G := G) (I := I) (a := a) hG) ?_ tri
    intro t ht
    simp only [mem_coe, mem_insert, mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact mem_filter.mpr ⟨by assumption, hCommon _ (by assumption)⟩
  have hDis : Disjoint I R := Finset.disjoint_left.mpr fun w hw hR => (mem_residue.mp hR).1 hw
  obtain ⟨S, hFourteen, hSafe⟩ := Submission.eleven_anchor_five_residual_exchange
    hi hSize ha hb hab hDis hFive hOnly hCommon hTriFree
  have hCard := hNo S hSafe
  omega

open Classical in
theorem eleven_anchor_five_two_ones_profile_excluded
    {G : SimpleGraph (Fin 67)} {I : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo : ∀ S, Safe G S → S.card ≤ 13)
    (hi : G.IsIndepSet I) (hLocal : OrdinaryLocal G I) (hSize : I.card = 11)
    (hFive : (residue (G := G) I).card = 5)
    (hOnes : (I.filter fun a => (privateGroup (G := G) I a).card = 1).card = 2)
    (hThrees : (I.filter fun a => (privateGroup (G := G) I a).card = 3).card = 9) : False := by
  classical
  let p := fun a => (privateGroup (G := G) I a).card
  let N := I.filter fun a => ¬ p a = 3
  let O := I.filter fun a => p a = 1
  have hN : N.card = 2 := by
    have h := card_filter_add_card_filter_not (s := I) (fun a => p a = 3)
    change (I.filter fun a => p a = 3).card + N.card = I.card at h
    change (I.filter fun a => p a = 3).card = 9 at hThrees
    omega
  have hON : O ⊆ N := by
    intro t ht
    have h := mem_filter.mp ht
    have htOne : p t = 1 := h.2
    exact mem_filter.mpr ⟨h.1, by omega⟩
  change O.card = 2 at hOnes
  have hBoth : O = N := eq_of_subset_of_card_le hON (by omega)
  obtain ⟨a,b,hab,hO⟩ := card_eq_two.mp (show O.card = 2 from hOnes)
  have ha : a ∈ O := hO.symm ▸ (by simp)
  have hb : b ∈ O := hO.symm ▸ (by simp)
  apply eleven_anchor_two_active_ones_impossible hG hNo hi hLocal hSize hFive
    (mem_filter.mp ha).1 (mem_filter.mp hb).1 hab (mem_filter.mp ha).2 (mem_filter.mp hb).2
  intro x hx t ht hxt
  by_cases h3 : p t = 3
  · have hempty := (eleven_anchor_link_caps hG hNo hi hSize ht).2.2.2 h3
    have hm : x ∈ tenAnchorLink (G := G) I t := mem_filter.mpr ⟨hx, hxt.symm⟩
    have := card_pos.mpr ⟨x, hm⟩
    omega
  · have hm : t ∈ N := mem_filter.mpr ⟨ht, h3⟩
    rwa [← hBoth, hO, mem_insert, mem_singleton] at hm

end Erdos151.Order67
