import Order67ThirteenHighTenMAtMostTwoNoSelectedRootExcessRound4
/-! A pinned seven-spoke mark bare-adjacent to the root sees only its mate in K. -/
namespace Erdos151.Order67.ElevenHighThirteen
open Finset SimpleGraph
open Erdos151.Order67.ManyHigh (bareRow)
noncomputable section
variable {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
open Classical in
theorem thirteen_ten_pinned_mark_root_bare_one_contact_round4
    {K : Finset (Fin 67)} {v z w : Fin 67}
    (hRootLow : ∀ x ∈ K \ H, Bare G v x)
    (hz7 : spokes G H z = 7) (hz8 : bareDegree G z = 8)
    (hwK : w ∈ K) (hwH : w ∈ H) (hzw : Bare G z w) (hvz : Bare G v z) :
    bareContacts G K z = 1 := by
  have hHighCard : (H.filter (Bare G z)).card = 1 := by
    have hh := bare_grade_spoke_split (G := G) (H := H) z
    change bareDegree G z = spokes G H z + (H.filter (Bare G z)).card at hh
    omega
  have hwZ : w ∈ H.filter (Bare G z) := mem_filter.mpr ⟨hwH,hzw⟩
  have hHighEq : H.filter (Bare G z) = {w} := by
    obtain ⟨a,ha⟩ := card_eq_one.mp hHighCard
    have hwa : w = a := by simpa [ha] using hwZ
    simpa [hwa] using ha
  have hEq : K.filter (Bare G z) = {w} := by
    ext x
    constructor
    · intro hx
      have hxK := (mem_filter.mp hx).1
      have hzx := (mem_filter.mp hx).2
      by_cases hxH : x ∈ H
      · have hxZ : x ∈ H.filter (Bare G z) := mem_filter.mpr ⟨hxH,hzx⟩
        simpa [hHighEq] using hxZ
      · have hvx := hRootLow x (mem_sdiff.mpr ⟨hxK,hxH⟩)
        exact False.elim (hvz.2 ⟨x,hvx.1.symm,hzx.1.symm⟩)
    · intro hx
      have he : x = w := by simpa using hx
      subst x
      exact mem_filter.mpr ⟨hwK,hzw⟩
  change (K.filter (Bare G z)).card = 1
  rw [hEq]
  simp
#print axioms thirteen_ten_pinned_mark_root_bare_one_contact_round4
end
end Erdos151.Order67.ElevenHighThirteen
