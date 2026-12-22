import Order67ThirteenHighTenRootedCutFamilyLuna

/-! An impure high with only bare ordinary low neighbours completes a triangle on the omitted highs. -/
namespace Erdos151.Order67.RankTenJoint
open Finset SimpleGraph
open scoped Classical

theorem impure_low_pure_neighbour_triangle {G : SimpleGraph (Fin 67)} {H P : Finset (Fin 67)}
    {x y : Fin 67} (hyP : y ∈ P) (hxy : Bare G x y) (hInd : G.IsIndepSet P)
    (hLP : ∀ j ∉ H, G.Adj y j → Bare G y j) (hImp : ¬ PureAt G y) :
    let Q := H \ insert x P
    ∃ u ∈ Q, ∃ v ∈ Q, G.Adj u v ∧ G.Adj y u ∧ G.Adj y v := by
  intro Q
  unfold PureAt at hImp
  push Not at hImp
  obtain ⟨u,hyu,hun⟩ := hImp
  obtain ⟨v,hvy,hvu⟩ := (show ∃ v, G.Adj v y ∧ G.Adj v u from by by_contra h; exact hun ⟨hyu,h⟩)
  have hQmem (j : Fin 67) (hyj : G.Adj y j) (hnb : ¬ Bare G y j) : j ∈ Q := by
    have hjH : j ∈ H := by by_contra h; exact hnb (hLP j h hyj)
    have hxB := hxy
    have hyx : Bare G y x := ⟨hxB.1.symm,fun ⟨w,h₁,h₂⟩ => hxB.2 ⟨w,h₂,h₁⟩⟩
    exact mem_sdiff.mpr ⟨hjH,fun hin => (mem_insert.mp hin).elim (fun h => hnb (h ▸ hyx))
      (fun hjP => hInd hyP hjP hyj.ne hyj)⟩
  exact ⟨u,hQmem u hyu hun,v,hQmem v hvy.symm (fun hb => hb.2 ⟨u,hyu.symm,hvu.symm⟩),
    hvu.symm,hyu,hvy.symm⟩

#print axioms impure_low_pure_neighbour_triangle
end Erdos151.Order67.RankTenJoint
