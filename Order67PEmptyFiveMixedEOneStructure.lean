import Order67PEmptyFiveMixedEOneAttachments

/-! Type-A terminal profiles force the inactive cycle with distinct attachments. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem noP_five_eone_structure_from_A_terminals
    {G : SimpleGraph (Fin 67)} {H L Q F : Finset (Fin 67)} {z : Fin 67} {f : Fin 67 → Fin 67}
    (hCover : H = (insert z L ∪ Q) ∪ F)
    (hF4 : F.card = 4) (hQ4 : Q.card = 4) (hFQ : Disjoint F Q)
    (hLeaf : ∀ u ∈ L, f u ∈ Q ∧ H.filter (G.Adj u) = {f u})
    (hz : bareContacts G H z = 0)
    (hA : ∃ a ∈ H, bareDegree G a = 10 ∧ spokes G H a = 7)
    (hARows : ∀ a ∈ H, bareDegree G a = 10 → spokes G H a = 7 →
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ (J ∩ Q).card = 1 ∧ (J ∩ F).card = 2 ∧
        (∀ x ∈ J ∩ (Q ∪ F), bareDegree G x = 10 ∧ spokes G H x = 7) ∧
        H.filter (Bare G a) ⊆ J ∧
        ∀ x ∈ H, x ∉ J → x ≠ a → bareContacts G J x ≤ 2) :
    (∀ a ∈ F, bareDegree G a = 10 ∧ spokes G H a = 7 ∧ bareContacts G F a = 2) ∧
    ∃ g : Fin 67 → Fin 67, Set.InjOn g (↑F : Set (Fin 67)) ∧ F.image g = Q ∧
      ∀ a ∈ F, g a ∈ Q ∧ bareDegree G (g a) = 10 ∧ spokes G H (g a) = 7 ∧
        F.filter (Bare G (g a)) = {a} := by
  have hFH : F ⊆ H := by rw [hCover]; exact subset_union_right
  have hSym {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
    ⟨h.1.symm,fun ⟨x,hx₁,hx₂⟩ => h.2 ⟨x,hx₂,hx₁⟩⟩
  let B := F.filter fun a => bareDegree G a = 10 ∧ spokes G H a = 7
  have hB : B.Nonempty := by
    obtain ⟨a,ha,ha10,ha7⟩ := hA
    obtain ⟨J,_,_,hJF,hType,_,_⟩ := hARows a ha ha10 ha7
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (J ∩ F).card by omega)
    obtain ⟨hxJ,hxF⟩ := mem_inter.mp hx
    exact ⟨x,mem_filter.mpr ⟨hxF,hType x (mem_inter.mpr ⟨hxJ,mem_union.mpr (Or.inr hxF)⟩)⟩⟩
  have hInactive (a : Fin 67) (ha : a ∈ F) (ha10 : bareDegree G a = 10) (ha7 : spokes G H a = 7) :
      ∃ J : Finset (Fin 67), G.IsIndepSet J ∧ (J ∩ Q).card = 1 ∧ (J ∩ F).card = 2 ∧
        (∀ x ∈ J ∩ (Q ∪ F), bareDegree G x = 10 ∧ spokes G H x = 7) ∧
        H.filter (Bare G a) = (J ∩ Q) ∪ (J ∩ F) ∧
        ∀ x ∈ H, x ∉ J → x ≠ a → bareContacts G J x ≤ 2 := by
    obtain ⟨J,hJ,hJQ,hJF,hType,hKeep,hCap⟩ := hARows a (hFH ha) ha10 ha7
    refine ⟨J,hJ,hJQ,hJF,hType,?_,hCap⟩
    apply eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨hxH,hax⟩ := mem_filter.mp hx
      have hxJ := hKeep hx
      rw [hCover] at hxH
      rcases mem_union.mp hxH with hm | hxF
      · rcases mem_union.mp hm with hxL | hxQ
        · rcases mem_insert.mp hxL with he | hxL
          · have hza := hSym (he ▸ hax)
            have hp : 0 < bareContacts G H z :=
              card_pos.mpr ⟨a,mem_filter.mpr ⟨hFH ha,hza⟩⟩
            omega
          · obtain ⟨hxQ,hRow⟩ := hLeaf x hxL
            have hh : a ∈ H.filter (G.Adj x) := mem_filter.mpr ⟨hFH ha,hax.1.symm⟩
            rw [hRow] at hh
            exact (disjoint_left.mp hFQ ha ((mem_singleton.mp hh).symm ▸ hxQ)).elim
        · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hxJ,hxQ⟩))
      · exact mem_union.mpr (Or.inr (mem_inter.mpr ⟨hxJ,hxF⟩))
    · have hDis : Disjoint (J ∩ Q) (J ∩ F) :=
        hFQ.symm.mono inter_subset_right inter_subset_right
      rw [card_union_of_disjoint hDis,hJQ,hJF]
      obtain ⟨he,he'⟩ := ManyHigh.bare_row_cut (G := G) (H := H) a
      rw [he'] at he
      change 3 ≤ bareContacts G H a
      omega
  have hB2 (a : Fin 67) (ha : a ∈ B) : 2 ≤ bareContacts G B a := by
    obtain ⟨haF,ha10,ha7⟩ := mem_filter.mp ha
    obtain ⟨J,_,_,hJF,hType,hRow,_⟩ := hInactive a haF ha10 ha7
    have hSub : J ∩ F ⊆ B.filter (Bare G a) := by
      intro x hx
      obtain ⟨hxJ,hxF⟩ := mem_inter.mp hx
      have hxB : x ∈ B := mem_filter.mpr
        ⟨hxF,hType x (mem_inter.mpr ⟨hxJ,mem_union.mpr (Or.inr hxF)⟩)⟩
      have hxHrow : x ∈ H.filter (Bare G a) := hRow.symm ▸ mem_union.mpr (Or.inr hx)
      exact mem_filter.mpr ⟨hxB,(mem_filter.mp hxHrow).2⟩
    have hh := card_le_card hSub
    rwa [hJF] at hh
  obtain ⟨hBF,hTwo⟩ := noP_five_eone_inactive_cycle hF4 (filter_subset _ _) hB hB2
  have hTypes (a : Fin 67) (ha : a ∈ F) : bareDegree G a = 10 ∧ spokes G H a = 7 := by
    have hh : a ∈ F.filter (fun x => bareDegree G x = 10 ∧ spokes G H x = 7) := hBF.symm ▸ ha
    exact (mem_filter.mp hh).2
  refine ⟨fun x hx => ⟨(hTypes x hx).1,(hTypes x hx).2,hTwo x hx⟩,
    noP_five_eone_cycle_attachments hF4 hQ4 hFQ hFH hTwo ?_⟩
  intro a ha
  obtain ⟨J,hJ,hJQ,_,hType,hRow,hCap⟩ := hInactive a ha (hTypes a ha).1 (hTypes a ha).2
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (J ∩ Q).card by omega)
  obtain ⟨hpJ,hpQ⟩ := mem_inter.mp hp
  have hpN : p ∈ H.filter (Bare G a) := hRow.symm ▸ mem_union.mpr (Or.inl hp)
  have hpType := hType p (mem_inter.mpr ⟨hpJ,mem_union.mpr (Or.inl hpQ)⟩)
  refine ⟨p,J,hpQ,(mem_filter.mp hpN).2,hpType.1,hpType.2,hJ,hpJ,?_,hCap⟩
  intro x hx
  obtain ⟨hxF,hax⟩ := mem_filter.mp hx
  have hh : x ∈ H.filter (Bare G a) := mem_filter.mpr ⟨hFH hxF,hax⟩
  rw [hRow] at hh
  rcases mem_union.mp hh with he | he
  · exact (mem_inter.mp he).1
  · exact (mem_inter.mp he).1

#print axioms noP_five_eone_structure_from_A_terminals
end Erdos151.Order67.ThirteenHighThirteen
