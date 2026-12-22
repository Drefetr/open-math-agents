import Order67ThirteenHighTenSelectedMateDeltaFiveRootSevenSuccessorRound4
/-! Swapping one old bare contact for a root-nonneighbor retains exactly seven. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
noncomputable section
variable {G : SimpleGraph (Fin 67)} {K : Finset (Fin 67)} {v z b : Fin 67}
open Classical in
theorem thirteen_ten_swap_root_seven_exact_round4
    (hbK : b ∈ K) (hvb : Bare G v b) (hzK : z ∉ K) (hvz : ¬ Bare G v z)
    (hOld : bareContacts G K v = 8) :
    bareContacts G (insert z (K.erase b)) v = 7 := by
  have hbF : b ∈ K.filter (Bare G v) := mem_filter.mpr ⟨hbK,hvb⟩
  have hFilter : (insert z (K.erase b)).filter (Bare G v) = (K.filter (Bare G v)).erase b := by
    ext t
    simp only [mem_filter,mem_insert,mem_erase]
    constructor
    · rintro ⟨he | ⟨htb,htK⟩,hvt⟩
      · subst t; exact False.elim (hvz hvt)
      · exact ⟨htb,htK,hvt⟩
    · rintro ⟨htb,htK,hvt⟩
      exact ⟨Or.inr ⟨htb,htK⟩,hvt⟩
  change ((insert z (K.erase b)).filter (Bare G v)).card = 7
  rw [hFilter,card_erase_of_mem hbF]
  change bareContacts G K v - 1 = 7
  omega
#print axioms thirteen_ten_swap_root_seven_exact_round4
end
end Erdos151.Order67.ElevenHighThirteen
