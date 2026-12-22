import Order67ThirteenHighTenSelectedMateDeltaFiveMarkSwapMateColumnRound4
/-! A different high mate leaves the old deficient mate deficient after the swap. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {u z m b : Fin 67}
private theorem flip_bare_other_mate {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun ⟨r,hra,hrb⟩ => h.2 ⟨r,hrb,hra⟩⟩
open Classical in
theorem thirteen_ten_mark_swap_other_mate_keeps_deficiency_round4
    (huH : u ∈ H) (hmH : m ∈ H) (hmu : m ≠ u)
    (hz8 : bareDegree G z = 8) (hz7 : spokes G H z = 7)
    (hzm : Bare G z m) (hbH : b ∉ H)
    (huHigh1 : bareContacts G (K ∩ H) u = 1) (huKcap : bareContacts G K u ≤ 2) :
    let J := insert z (K.erase b)
    ¬ Bare G u z ∧ bareContacts G (J ∩ H) u = 1 ∧ bareContacts G J u ≤ 2 := by
  intro J
  have hzHigh1 : (H.filter (Bare G z)).card = 1 := by
    have hh := bare_grade_spoke_split (G := G) (H := H) z
    change bareDegree G z = spokes G H z + (H.filter (Bare G z)).card at hh
    omega
  have hmF : m ∈ H.filter (Bare G z) := mem_filter.mpr ⟨hmH,hzm⟩
  have huz : ¬ Bare G u z := by
    intro huz
    have huF : u ∈ H.filter (Bare G z) := mem_filter.mpr ⟨huH,flip_bare_other_mate huz⟩
    have hh : 1 < (H.filter (Bare G z)).card := one_lt_card.mpr ⟨m,hmF,u,huF,hmu⟩
    omega
  have hHigh : J ∩ H = insert z (K ∩ H) ∩ H := by
    ext t
    simp only [J,mem_inter,mem_insert,mem_erase]
    constructor
    · rintro ⟨he | ⟨htb,htK⟩,htH⟩
      · exact ⟨Or.inl he,htH⟩
      · exact ⟨Or.inr ⟨htK,htH⟩,htH⟩
    · rintro ⟨he | ⟨htK,htH⟩,htH'⟩
      · exact ⟨Or.inl he,htH'⟩
      · have htb : t ≠ b := fun he => hbH (he ▸ htH)
        exact ⟨Or.inr ⟨htb,htK⟩,htH⟩
  have hSubHigh : (J ∩ H).filter (Bare G u) = (K ∩ H).filter (Bare G u) := by
    ext t
    simp only [J,mem_filter,mem_inter,mem_insert,mem_erase]
    constructor
    · rintro ⟨⟨he | ⟨htb,htK⟩,htH⟩,hut⟩
      · subst t; exact False.elim (huz hut)
      · exact ⟨⟨htK,htH⟩,hut⟩
    · rintro ⟨⟨htK,htH⟩,hut⟩
      have htb : t ≠ b := fun he => hbH (he ▸ htH)
      exact ⟨⟨Or.inr ⟨htb,htK⟩,htH⟩,hut⟩
  have hHigh1 : bareContacts G (J ∩ H) u = 1 := by
    change ((J ∩ H).filter (Bare G u)).card = 1
    rw [hSubHigh]
    exact huHigh1
  have hSub : J.filter (Bare G u) ⊆ K.filter (Bare G u) := by
    intro t ht
    have htJ := (mem_filter.mp ht).1
    have hut := (mem_filter.mp ht).2
    change t ∈ insert z (K.erase b) at htJ
    rcases mem_insert.mp htJ with he | he
    · subst t; exact False.elim (huz hut)
    · exact mem_filter.mpr ⟨mem_of_mem_erase he,hut⟩
  have hh := card_le_card hSub
  change bareContacts G J u ≤ bareContacts G K u at hh
  exact ⟨huz,hHigh1,by omega⟩
#print axioms thirteen_ten_mark_swap_other_mate_keeps_deficiency_round4
end
end Erdos151.Order67.ElevenHighThirteen
