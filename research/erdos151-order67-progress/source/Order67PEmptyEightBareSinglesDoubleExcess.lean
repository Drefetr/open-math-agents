import Order67PEmptyEightBareSinglesK6Rows

/-! A grade-ten double center in a six-hub terminal spends excess on a high. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_eight_k6_double_ten_high_excess
    {G : SimpleGraph (Fin 67)} {H J : Finset (Fin 67)} {u p a b : Fin 67}
    (hCount : (H.filter fun y => spokes G H y = 8).card = 8)
    (hJ : G.IsIndepSet J) (ht : (J ∩ H).card = 7) (hab : Bare G a b) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    let S := J ∩ H
    u ∈ U → (J ∩ U).card = 6 → p ∈ J ∩ X →
    bareDegree G p = 10 → spokes G H p ≤ 6 → bareContacts G U p = 2 →
    a ∈ X → b ∈ X → bareContacts G U a = 1 → bareContacts G U b = 1 →
    (∀ x ∈ X, x ≠ a → x ≠ b → bareContacts G U x = 2) →
    (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G S y - (if y ∈ U then 1 else 0))) ≤ 2 →
    ∃ q ∈ X, 3 ≤ bareContacts G S q := by
  intro U X S hu hk hp hp10 hp6 hp2 ha hb ha1 hb1 hD hBudget
  have hSym {x y : Fin 67} (h : Bare G x y) : Bare G y x :=
    ⟨h.1.symm,fun ⟨w,hw₁,hw₂⟩ => h.2 ⟨w,hw₂,hw₁⟩⟩
  let W := (H \ J).erase u
  let g := fun y => 2 - bareContacts G S y - (if y ∈ U then 1 else 0)
  obtain ⟨hJX,hOmit,hδ,hRow⟩ := noP_eight_zero_pair_k6_rows hCount ht hk hp
  change J ∩ X = {p} at hJX
  change (U \ J).card = 2 at hOmit
  have haP : a ≠ p := fun h => by rw [h,hp2] at ha1; omega
  have hbP : b ≠ p := fun h => by rw [h,hp2] at hb1; omega
  have hOutside (x : Fin 67) (hx : x ∈ X) (hxp : x ≠ p) : x ∈ W := by
    obtain ⟨hxH,hxU⟩ := mem_sdiff.mp hx
    refine mem_erase.mpr ⟨fun h => hxU (h.symm ▸ hu),mem_sdiff.mpr ⟨hxH,?_⟩⟩
    intro hxJ
    have hh : x ∈ J ∩ X := mem_inter.mpr ⟨hxJ,hx⟩
    rw [hJX] at hh
    exact hxp (mem_singleton.mp hh)
  have hOneMiss : ¬ Bare G a p ∨ ¬ Bare G b p := by
    by_contra! hn
    exact hab.2 ⟨p,hn.1.1.symm,hn.2.1.symm⟩
  have hD1 (y : Fin 67) (hy : y ∈ X) (hyp : y ≠ p) (hy1 : bareContacts G U y = 1)
      (hn : ¬ Bare G y p) : 1 ≤ ∑ y ∈ W, g y := by
    have hh := hRow y
    change bareContacts G S y = (if Bare G y p then 1 else 0) + bareContacts G (J ∩ U) y at hh
    rw [if_neg hn] at hh
    have hU : bareContacts G (J ∩ U) y ≤ bareContacts G U y :=
      card_le_card (filter_subset_filter _ inter_subset_right)
    have hDef := single_le_sum (s := W) (f := g) (fun _ _ => Nat.zero_le _) (hOutside y hy hyp)
    have he : g y = 2 - bareContacts G S y := by simp [g,(mem_sdiff.mp hy).2]
    omega
  have hShort : 1 ≤ ∑ y ∈ W, g y :=
    hOneMiss.elim (hD1 a ha haP ha1) (hD1 b hb hbP hb1)
  change (∑ x ∈ S, (7 - spokes G H x)) = 7 - spokes G H p at hδ
  change (∑ x ∈ S, (7 - spokes G H x)) + bareRemainingExcess G H J u + (∑ y ∈ W, g y) ≤ 2 at hBudget
  have hp6' : spokes G H p = 6 := by omega
  have hpX := (mem_inter.mp hp).2
  have hpJ := (mem_inter.mp hp).1
  have hX2 : bareContacts G X p = 2 := by
    obtain ⟨hh,he⟩ := ManyHigh.bare_row_cut (G := G) (H := H) p
    rw [he] at hh
    have h := bareContacts_partition (G := G) (I := H) (H := U) p
    rw [inter_eq_right.mpr (filter_subset _ _),hp2] at h
    change bareContacts G X p + 2 = bareContacts G H p at h
    omega
  have hNew : ∃ q ∈ X, q ≠ a ∧ q ≠ b ∧ Bare G p q := by
    by_contra! hn
    have hSub : X.filter (Bare G p) ⊆ {a,b} := by
      intro x hx
      obtain ⟨hxX,hpx⟩ := mem_filter.mp hx
      by_cases hxa : x = a
      · exact mem_insert.mpr (Or.inl hxa)
      · by_cases hxb : x = b
        · exact mem_insert.mpr (Or.inr (mem_singleton.mpr hxb))
        · exact (hn x hxX hxa hxb hpx).elim
    have he : X.filter (Bare G p) = {a,b} := eq_of_subset_of_card_le hSub (by
      rw [card_pair hab.1.ne]
      exact hX2.ge)
    have haP : a ∈ X.filter (Bare G p) := he.symm ▸ mem_insert_self _ _
    have hbP : b ∈ X.filter (Bare G p) := he.symm ▸ mem_insert_of_mem (mem_singleton_self _)
    exact hab.2 ⟨p,(mem_filter.mp haP).2.1,(mem_filter.mp hbP).2.1⟩
  obtain ⟨q,hq,hqa,hqb,hpq⟩ := hNew
  have hq2 := hD q hq hqa hqb
  have hLeaf : U.filter (Bare G p) = U \ J := by
    apply eq_of_subset_of_card_le
    · exact fun x hx => mem_sdiff.mpr ⟨(mem_filter.mp hx).1,fun h =>
        hJ hpJ h (mem_filter.mp hx).2.1.ne (mem_filter.mp hx).2.1⟩
    · rw [hOmit]
      exact hp2.ge
  have hQSub : U.filter (Bare G q) ⊆ S.filter (Bare G q) := by
    intro x hx
    obtain ⟨hxU,hqx⟩ := mem_filter.mp hx
    have hxJ : x ∈ J := by
      by_contra h
      have hpx := (mem_filter.mp (show x ∈ U.filter (Bare G p) from
        hLeaf.symm ▸ mem_sdiff.mpr ⟨hxU,h⟩)).2
      exact hpq.2 ⟨x,hpx.1.symm,hqx.1.symm⟩
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨hxJ,(mem_filter.mp hxU).1⟩,hqx⟩
  have hQBig : insert p (U.filter (Bare G q)) ⊆ S.filter (Bare G q) :=
    insert_subset (mem_filter.mpr ⟨mem_inter.mpr ⟨hpJ,(mem_sdiff.mp hpX).1⟩,hSym hpq⟩) hQSub
  have hh := card_le_card hQBig
  rw [card_insert_of_notMem (fun h => (mem_sdiff.mp hpX).2 (mem_filter.mp h).1),
    show (U.filter (Bare G q)).card = 2 from hq2] at hh
  exact ⟨q,hq,hh⟩

#print axioms noP_eight_k6_double_ten_high_excess
end Erdos151.Order67.ThirteenHighThirteen
