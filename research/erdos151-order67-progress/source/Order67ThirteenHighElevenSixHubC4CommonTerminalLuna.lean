import Order67ThirteenHighElevenExceptionServedFiberCapLuna

namespace Erdos151.Order67
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open ManyHigh (bareRow)
open scoped Classical

private theorem bareSymmC4FiberLuna {G : SimpleGraph (Fin 67)} {x y : Fin 67}
    (h : Bare G x y) : Bare G y x :=
  ⟨h.1.symm, fun ⟨z,hzy,hzx⟩ => h.2 ⟨z,hzx,hzy⟩⟩

/-- If a c=4 exception serves three of six hubs, each genuine terminal at a
served hub selects the same complementary triple of c=6 hubs. Thus these
terminals have a shared four-vertex high core: the exception and that triple. -/
theorem rank_eleven_exact_six_c4_fiber_common_terminal_luna
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)} {q : Fin 67}
    (c : ManyHigh.Context G H) (hH : H.card = 13) (hAlpha : G.indepNum = 11)
    (hSp : ∀ x ∈ H, spokes G H x ≤ 6)
    (hGrade : ∀ x ∈ H, bareDegree G x = 9)
    (hHub : (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)).card = 6)
    (hq4 : spokes G H q = 4) (F : Finset (Fin 67))
    (hF : F ⊆ H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6))
    (hFcard : F.card = 3)
    (hServes : ∀ p ∈ F, q ∈ bareRow G p ∩ H) :
    ∀ p ∈ F, ∃ J : Finset (Fin 67), G.IsIndepSet J ∧
      (J ∩ H).card = 5 ∧ bareRow G p ∩ H ⊆ J ∧ q ∈ J ∧
      (J ∩ H).filter (fun x => spokes G H x = 6) =
        (H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)) \ F := by
  classical
  let P := H.filter (fun x => bareDegree G x = 9 ∧ spokes G H x = 6)
  let B := P \ F
  have hBcard : B.card = 3 := by
    change (P \ F).card = 3
    have hF' : F ⊆ P := by simpa [P] using hF
    have hPcard : P.card = 6 := by simpa [P] using hHub
    have hsplit := Finset.card_sdiff_add_card_eq_card hF'
    rw [hPcard,hFcard] at hsplit
    omega
  intro p hp
  have hpP := hF hp
  have hpH := (mem_filter.mp hpP).1
  have hp6 := (mem_filter.mp hpP).2.2
  obtain ⟨J,hJ,_,_,hWidth,hOld,hqJ,_,_,_,hFour⟩ :=
    rank_eleven_exception_served_hub_ten_profile
      c hH hAlpha hSp hGrade hpH hp6 (hServes p hp) (Or.inr hq4)
  let S := (J ∩ H).filter (fun x => spokes G H x = 6)
  have hSsub : S ⊆ B := by
    intro x hx
    have hxJH := (mem_filter.mp hx).1
    have hxJ := (mem_inter.mp hxJH).1
    have hxH := (mem_inter.mp hxJH).2
    have hx6 := (mem_filter.mp hx).2
    have hxP : x ∈ P := mem_filter.mpr ⟨hxH,⟨hGrade x hxH,hx6⟩⟩
    refine mem_sdiff.mpr ⟨hxP,?_⟩
    intro hxF
    have hqRow := hServes x hxF
    have hxqBare : Bare G x q := by simpa [bareRow] using (mem_inter.mp hqRow).1
    have hqxBare : Bare G q x := bareSymmC4FiberLuna hxqBare
    have hqxNe : q ≠ x := by
      intro he
      subst x
      omega
    exact hJ hqJ hxJ hqxNe hqxBare.1
  have hSlo : 3 ≤ S.card := hFour hq4
  have hSeq : S = B := eq_of_subset_of_card_le hSsub (by omega)
  refine ⟨J,hJ,hWidth,hOld,hqJ,?_⟩
  simpa [S,B,P] using hSeq

#print axioms rank_eleven_exact_six_c4_fiber_common_terminal_luna
end Erdos151.Order67
