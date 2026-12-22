import Order67ThirteenHighTwelveNoEightElevenAActiveProfile

/-! The active V external high cannot also meet the unique grade-ten high. -/
namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow bare_row_cut)

open Classical in
theorem rank_twelve_no_eight_eleven_a_external_v_misses_p
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {p q v : Fin 67}
    (hpH : p ∈ H) (hp10 : bareDegree G p = 10)
    (hqH : q ∈ H) (hq8 : bareDegree G q = 8) (hq7 : spokes G H q = 7)
    (hvH : v ∈ H) (hv9 : bareDegree G v = 9) (hvq : Bare G v q) :
    ¬ Bare G p q := by
  intro hpq
  have hpv : p ≠ v := by intro he; subst p; omega
  have hSym : ∀ x y, Bare G x y → Bare G y x := by
    intro x y h; exact ⟨h.1.symm, fun ⟨z, hyz, hxz⟩ => h.2 ⟨z, hxz, hyz⟩⟩
  have hSub : ({p,v} : Finset (Fin 67)) ⊆ bareRow G q ∩ H := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    . exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hSym _ _ hpq⟩, hpH⟩
    . exact mem_inter.mpr ⟨mem_filter.mpr ⟨mem_univ _, hSym _ _ hvq⟩, hvH⟩
  have hCard := card_le_card hSub
  have hCut := (bare_row_cut (G := G) (H := H) q).1
  simp [hpv] at hCard
  omega

#print axioms rank_twelve_no_eight_eleven_a_external_v_misses_p
end Erdos151.Order67
