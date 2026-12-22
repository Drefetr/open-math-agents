import Order67ThirteenHighTwelveTwoMarkBareNineSixHighSplit
import Order67ThirteenHighTwelveTwoMarkBareNineShapePropagation

/-! On the physical six-high support, grade nine propagates to both old spokes. -/
namespace Erdos151.Order67.AfterIsolation
open Finset SimpleGraph
open LocalEndpoint (Endpoint)
open ManyHigh (bareRow)
open ElevenHighThirteen (spokes)
open scoped Classical

theorem bare_nine_eleven_two_hubs_marks_grade_propagation
    {G : SimpleGraph (Fin 67)} {H A M : Finset (Fin 67)} {u : Fin 67}
    (ctx : ManyHigh.Context G H) (e : Endpoint G H (bareRow G u))
    (hu : u ∈ H) (hu7 : spokes G H u = 7) (hu9 : bareDegree G u = 9)
    (hn : e.J.card = 11) (hw : e.width = 6)
    (hA : A ⊆ e.J ∩ H) (hM : M ⊆ e.J ∩ H)
    (hA2 : A.card = 2) (hM2 : M.card = 2)
    (hAM : Disjoint A M) (hAB : Disjoint A (bareRow G u ∩ H))
    (hMB : Disjoint M (bareRow G u ∩ H))
    (hAcap : ∀ z ∈ A, bareDegree G z ≤ 10)
    (hMcap : ∀ z ∈ M, bareDegree G z ≤ 8)
    (hBcap : ∀ z ∈ bareRow G u ∩ H, bareDegree G z ≤ 9) :
    ∀ v ∈ bareRow G u ∩ H, bareDegree G v = 9 := by
  let B := bareRow G u ∩ H
  have hB2 : B.card = 2 := by
    have hc := (ManyHigh.bare_row_cut (G := G) (H := H) u).1
    change B.card + spokes G H u = bareDegree G u at hc
    omega
  obtain ⟨p,q,hpq,hPair⟩ := card_eq_two.mp hB2
  have hp : p ∈ B := by rw [hPair]; simp
  have hq : q ∈ B := by rw [hPair]; simp
  have hpOut : p ∉ A ∪ M := by
    intro hh
    rcases mem_union.mp hh with ha | hm
    · exact (Finset.disjoint_left.mp hAB) ha hp
    · exact (Finset.disjoint_left.mp hMB) hm hp
  have hqOut : q ∉ A ∪ M := by
    intro hh
    rcases mem_union.mp hh with ha | hm
    · exact (Finset.disjoint_left.mp hAB) ha hq
    · exact (Finset.disjoint_left.mp hMB) hm hq
  have hSplit := bare_nine_eleven_six_high_exact_split e hu7 hu9 hn hw hA hM hA2 hM2 hAM hAB hMB
  have hParts : ∀ v ∈ B, ∃ w,
      (e.J ∩ H).erase v = (A ∪ M) ∪ {w} ∧
      w ∉ A ∪ M ∧ bareDegree G w ≤ 9 := by
    intro v hv
    have hvPair : v = p ∨ v = q := by simpa [hPair] using hv
    rcases hvPair with hvp | hvq
    · subst v
      refine ⟨q,?_,hqOut,hBcap q hq⟩
      rw [hSplit]
      change ((A ∪ M) ∪ B).erase p = _
      rw [hPair]
      ext z
      simp only [mem_erase,mem_union,mem_insert,mem_singleton]
      by_cases hzp : z = p <;> by_cases hzq : z = q <;> simp_all [mem_union]
    · subst v
      refine ⟨p,?_,hpOut,hBcap p hp⟩
      rw [hSplit]
      change ((A ∪ M) ∪ B).erase q = _
      rw [hPair]
      ext z
      simp only [mem_erase,mem_union,mem_insert,mem_singleton]
      by_cases hzp : z = p <;> by_cases hzq : z = q <;> simp_all [mem_union]
  have hLower := bare_nine_eleven_two_hubs_two_marks_propagation ctx e hu hu7 hu9 hn hw
    hAM hA2 hM2 hAcap hMcap hParts
  intro v hv
  have hl := hLower v hv
  have hh := hBcap v hv
  omega

#print axioms bare_nine_eleven_two_hubs_marks_grade_propagation
end Erdos151.Order67.AfterIsolation
