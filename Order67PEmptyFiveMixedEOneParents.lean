import Order67PEmptyFiveMixedEOneTopology

/-! Named active and inactive classes in the one-exceptional case. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_eone_parents
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    (∃ u ∈ U, ∃ p ∈ X, Bare G u p) → (U.filter (fun x => bareDegree G x = 8)).card = 1 →
    ∃ z ∈ U, ∃ f : Fin 67 → Fin 67,
      let L := U.erase z
      let Q := L.image f
      bareDegree G z = 8 ∧ bareContacts G H z = 0 ∧ Q ⊆ X ∧ Set.InjOn f (↑L : Set (Fin 67)) ∧
        (∀ u ∈ L, Bare G u (f u) ∧ H.filter (G.Adj u) = {f u}) := by
  intro U X hMixed he
  obtain ⟨z,hzU,hz8,hz0,hLeaves,hInject⟩ := noP_five_mixed_one_exceptional_topology
    hG hNo14 hH hLow hSpokes hAlpha hP hCount hMixed he
  let L := U.erase z
  let f (u : Fin 67) := if hu : u ∈ L then
    Classical.choose (hLeaves u (mem_erase.mp hu).2 (mem_erase.mp hu).1).2.2 else u
  have hf (u : Fin 67) (hu : u ∈ L) : f u ∈ X ∧ Bare G u (f u) := by
    have h := Classical.choose_spec (hLeaves u (mem_erase.mp hu).2 (mem_erase.mp hu).1).2.2
    simpa only [f,dif_pos hu] using And.intro h.1 h.2.1
  refine ⟨z,hzU,f,hz8,hz0,?_,?_,?_⟩
  · intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact (hf u hu).1
  · intro u hu v hv h
    have ⟨huz,huU⟩ := mem_erase.mp (show u ∈ L from hu)
    have ⟨hvz,hvU⟩ := mem_erase.mp (show v ∈ L from hv)
    exact hInject u huU huz v hvU hvz (f u) (hf u hu).1 (hf u hu).2 (h.symm ▸ (hf v hv).2)
  · intro u hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp (mem_erase.mp hu).2
    have ⟨hpX,hup⟩ := hf u hu
    exact ⟨hup,(noP_five_bare_mixed_endpoint_is_high_leaf hG hNo14 hH hLow hSpokes hAlpha hP
      huH hu8 (mem_sdiff.mp hpX).1 hup).2⟩

#print axioms noP_five_eone_parents
end Erdos151.Order67.ThirteenHighThirteen
