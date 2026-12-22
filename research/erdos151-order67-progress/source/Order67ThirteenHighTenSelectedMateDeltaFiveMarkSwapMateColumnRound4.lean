import Order67ThirteenHighTenSelectedMateDeltaFiveOmittedMarkLowSupportRound4
/-! The inserted mark either repairs the deficient mate or creates a new three-contact high. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K J : Finset (Fin 67)} {v z u : Fin 67}
private theorem flip_bare_mate {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun ⟨r,hra,hrb⟩ => h.2 ⟨r,hrb,hra⟩⟩
open Classical in
theorem thirteen_ten_mark_swap_mate_column_round4
    (hJ : G.IsIndepSet J) (hzJ : z ∈ J) (hzH : z ∈ H) (hzK : z ∉ K)
    (hz8 : bareDegree G z = 8) (hz7 : spokes G H z = 7)
    (hzHigh0 : bareContacts G (K ∩ H) z = 0) (hvz : ¬ Bare G v z)
    (hHigh : J ∩ H = insert z (K ∩ H))
    (hFull : ∀ t ∈ (((H \ K).erase v).erase z).erase u, bareContacts G (K ∩ H) t = 2) :
    ∃ m ∈ ((H \ K).erase v).erase z, Bare G z m ∧ m ∉ J ∧
      (m = u ∨ 3 ≤ bareContacts G J m) := by
  have hzHigh1 : bareContacts G H z = 1 := by
    have hh := bare_grade_spoke_split (G := G) (H := H) z
    omega
  have hOne : (H.filter (Bare G z)).card = 1 := hzHigh1
  obtain ⟨m,hmF⟩ := card_pos.mp (by omega : 0 < (H.filter (Bare G z)).card)
  have hmH := (mem_filter.mp hmF).1
  have hzm := (mem_filter.mp hmF).2
  have hmz : m ≠ z := hzm.1.ne.symm
  have hmv : m ≠ v := fun he => hvz (he ▸ flip_bare_mate hzm)
  have hmK : m ∉ K := by
    intro hmK
    have hh : 0 < bareContacts G (K ∩ H) z :=
      card_pos.mpr ⟨m,mem_filter.mpr ⟨mem_inter.mpr ⟨hmK,hmH⟩,hzm⟩⟩
    omega
  have hmR : m ∈ ((H \ K).erase v).erase z :=
    mem_erase.mpr ⟨hmz,mem_erase.mpr ⟨hmv,mem_sdiff.mpr ⟨hmH,hmK⟩⟩⟩
  have hmJ : m ∉ J := fun hmJ => hJ hzJ hmJ hzm.1.ne hzm.1
  refine ⟨m,hmR,hzm,hmJ,?_⟩
  by_cases hmu : m = u
  · exact Or.inl hmu
  · right
    have hmOld := hFull m (mem_erase.mpr ⟨hmu,hmR⟩)
    have hzNot : z ∉ K ∩ H := fun h => hzK (mem_inter.mp h).1
    have hmzBare := flip_bare_mate hzm
    have hFilter : (J ∩ H).filter (Bare G m) =
        insert z ((K ∩ H).filter (Bare G m)) := by
      rw [hHigh]
      ext t
      by_cases he : t = z
      · subst t; simp [hmzBare]
      · simp [he]
    have hzNotFilter : z ∉ (K ∩ H).filter (Bare G m) :=
      fun h => hzNot (mem_filter.mp h).1
    have h3 : bareContacts G (J ∩ H) m = 3 := by
      change ((J ∩ H).filter (Bare G m)).card = 3
      rw [hFilter,card_insert_of_notMem hzNotFilter]
      change bareContacts G (K ∩ H) m + 1 = 3
      omega
    have hh := card_le_card (filter_subset_filter (Bare G m) (show J ∩ H ⊆ J from inter_subset_left))
    change bareContacts G (J ∩ H) m ≤ bareContacts G J m at hh
    omega
#print axioms thirteen_ten_mark_swap_mate_column_round4
end
end Erdos151.Order67.ElevenHighThirteen
