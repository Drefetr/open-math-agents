import Order67ThirteenHighTwelveAllNineWeighted
import Order67ThirteenHighTwelveNoEightNoAGradeTenAmbient

/-! In the no-eight-spoke branch, every maximum twelve-set has at least four (8,7) highs. -/
namespace Erdos151.Order67

open Finset SimpleGraph
open ElevenHighThirteen (spokes)

open Classical in
theorem rank_twelve_no_eight_original_maximum_four_eight_seven
    {G : SimpleGraph (Fin 67)} (hG : G.CliqueFree 4) (hHigh : highCount G = 13)
    (hNo14 : ∀ I, Safe G I → I.card ≤ 13) (hAlpha : G.indepNum = 12) :
    let H := (univ : Finset (Fin 67)).filter (fun v => 6 ≤ bareDegree G v)
    (∀ v ∈ H, spokes G H v ≤ 7) →
    ∀ I : Finset (Fin 67), G.IsIndepSet I → I.card = 12 →
      4 ≤ ((I ∩ H).filter (fun v => bareDegree G v = 8 ∧ spokes G H v = 7)).card := by
  intro H hSp I hI hI12
  have hH : H.card = 13 := hHigh
  have hLow (v : Fin 67) (hv : v ∉ H) : bareDegree G v ≤ 5 := by
    by_contra! h
    exact hv (mem_filter.mpr ⟨mem_univ _,h⟩)
  have ctx : ManyHigh.Context G H :=
    ⟨hG,hNo14,by omega,hLow,fun v hv => (hSp v hv).trans (by decide)⟩
  obtain ⟨hTen,hNoA⟩ := rank_twelve_no_eight_weighted_grade_ten_no_nine_seven hG hHigh hNo14 hAlpha hSp
  by_contra! hSmall
  obtain ⟨p,hpH,hp10⟩ := hTen
  exact rank_twelve_no_eight_noA_small_z_excludes_grade_ten ctx hH hAlpha hSp hNoA hI hI12
    (by omega) p hpH hp10

#print axioms rank_twelve_no_eight_original_maximum_four_eight_seven
end Erdos151.Order67
