import Order67ThirteenHighTenSelectedMateDeltaFiveWidthSixResidualExcessRound4
/-! A repaired deficient mate gains exactly the inserted mark and keeps its old contacts. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H K : Finset (Fin 67)} {u z b : Fin 67}
private theorem flip_bare_repair {a b : Fin 67} (h : Bare G a b) : Bare G b a :=
  ⟨h.1.symm,fun ⟨r,hra,hrb⟩ => h.2 ⟨r,hrb,hra⟩⟩
open Classical in
theorem thirteen_ten_mark_swap_repairs_mate_contacts_round4
    (hzK : z ∉ K) (huz : Bare G u z) (hzb : Bare G z b)
    (huHigh1 : bareContacts G (K ∩ H) u = 1) :
    let J := insert z (K.erase b)
    bareContacts G J u = 2 + bareContacts G (K \ H) u := by
  intro J
  have hub : ¬ Bare G u b := by
    intro hub
    exact huz.2 ⟨b,hub.1.symm,hzb.1.symm⟩
  have hFilterErase : (K.erase b).filter (Bare G u) = K.filter (Bare G u) := by
    ext t
    simp only [mem_filter,mem_erase]
    constructor
    · rintro ⟨⟨htb,htK⟩,hut⟩
      exact ⟨htK,hut⟩
    · rintro ⟨htK,hut⟩
      have htb : t ≠ b := by intro he; subst t; exact hub hut
      exact ⟨⟨htb,htK⟩,hut⟩
  have hzNot : z ∉ (K.erase b).filter (Bare G u) := fun h => hzK (mem_of_mem_erase (mem_filter.mp h).1)
  have hFilter : J.filter (Bare G u) = insert z (K.filter (Bare G u)) := by
    change (insert z (K.erase b)).filter (Bare G u) = _
    rw [filter_insert]
    simp only [if_pos huz,hFilterErase]
  have hzNotK : z ∉ K.filter (Bare G u) := fun h => hzK (mem_filter.mp h).1
  have hJcontacts : bareContacts G J u = bareContacts G K u + 1 := by
    change (J.filter (Bare G u)).card = _
    rw [hFilter,card_insert_of_notMem hzNotK]
    rfl
  have hPart := bareContacts_partition (G := G) (I := K) (H := H) u
  omega
#print axioms thirteen_ten_mark_swap_repairs_mate_contacts_round4
end
end Erdos151.Order67.ElevenHighThirteen
