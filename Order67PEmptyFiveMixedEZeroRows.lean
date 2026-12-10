import Order67PEmptyFiveMixedEOneTopology

/-! The three inactive highs and the selected companions at a zero-exceptional leaf. -/
namespace Erdos151.Order67.ThirteenHighThirteen
open Finset SimpleGraph
open ElevenHighThirteen (spokes)
open TwelveHighUpper (eightTenHighs)

open Classical in
theorem noP_five_mixed_zero_exceptional_rows
    {G : SimpleGraph (Fin 67)} {H : Finset (Fin 67)}
    (hG : G.CliqueFree 4) (hNo14 : ∀ S, Safe G S → S.card ≤ 13)
    (hH : H.card = 13) (hLow : ∀ v ∉ H, bareDegree G v ≤ 5)
    (hSpokes : ∀ v ∈ H, spokes G H v ≤ 8) (hAlpha : G.indepNum = 13)
    (hP : eightTenHighs G H = ∅)
    (hCount : (H.filter fun y => spokes G H y = 8).card = 5)
    (hMixed : ∃ u ∈ H.filter (fun y => spokes G H y = 8),
      ∃ p ∈ H \ (H.filter (fun y => spokes G H y = 8)), Bare G u p)
    (hNoExceptional : ((H.filter fun y => spokes G H y = 8).filter
      (fun y => bareDegree G y = 8)).card = 0) :
    let U := H.filter fun y => spokes G H y = 8
    let X := H \ U
    ∃ f : Fin 67 → Fin 67,
      let Q := U.image f
      let F := X \ Q
      Q ⊆ X ∧ Q.card = 5 ∧ F.card = 3 ∧
      (∀ u ∈ U, Bare G u (f u) ∧ H.filter (G.Adj u) = {f u}) ∧
      ∀ u ∈ U, ∃ J : Finset (Fin 67), G.IsIndepSet J ∧
        J ∩ U = U.erase u ∧ f u ∈ J ∩ X ∧ (J ∩ X).card = 3 ∧ (J ∩ F).card = 2 ∧
        27 ≤ (∑ x ∈ J ∩ X, bareDegree G x) ∧
        (∑ x ∈ J ∩ H, (7 - spokes G H x)) +
          (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y -
            (if y ∈ U then 1 else 0))) ≤ 1 := by
  intro U X
  obtain ⟨hTopology,hInject⟩ := noP_five_mixed_zero_exceptional_topology hG hNo14 hH hLow
    hSpokes hAlpha hP hCount hMixed hNoExceptional
  let f (u : Fin 67) := if h : u ∈ U then Classical.choose (hTopology u h).2.2 else u
  let Q := U.image f
  let F := X \ Q
  have hf (u : Fin 67) (hu : u ∈ U) : f u ∈ X ∧ Bare G u (f u) := by
    simpa only [f,dif_pos hu] using
      And.intro (Classical.choose_spec (hTopology u hu).2.2).1
        (Classical.choose_spec (hTopology u hu).2.2).2.1
  have hQX : Q ⊆ X := by
    intro p hp
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hp
    exact (hf u hu).1
  have hQ5 : Q.card = 5 := by
    rw [card_image_of_injOn]
    · exact hCount
    · intro u hu w hw he
      exact hInject u hu w hw (f u) (hf u hu).1 (hf u hu).2 (he.symm ▸ (hf w hw).2)
  have hX8 : X.card = 8 := by rw [card_sdiff_of_subset (filter_subset _ _),hH,hCount]
  have hF3 : F.card = 3 := by rw [card_sdiff_of_subset hQX,hX8,hQ5]
  refine ⟨f,hQX,hQ5,hF3,?_,?_⟩
  · intro u hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp hu
    obtain ⟨hpX,hup⟩ := hf u hu
    exact ⟨hup,(noP_five_bare_mixed_endpoint_is_high_leaf hG hNo14 hH hLow hSpokes hAlpha hP
      huH hu8 (mem_sdiff.mp hpX).1 hup).2⟩
  · intro u hu
    obtain ⟨huH,hu8⟩ := mem_filter.mp hu
    obtain ⟨hpX,hup⟩ := hf u hu
    obtain ⟨hpH,hpU⟩ := mem_sdiff.mp hpX
    have hpNot8 : spokes G H (f u) ≠ 8 := fun h => hpU (mem_filter.mpr ⟨hpH,h⟩)
    obtain ⟨J,hJ,_,hpJ,huJ,_,hH7,_,hU4,hBudget,hRaw,_⟩ :=
      noP_five_mixed_terminal_selected_X_sum hG hNo14 hH hLow hSpokes hAlpha hP hCount
        huH hu8 hpH hpNot8 hup
    have hJU : J ∩ U = U.erase u := by
      apply eq_of_subset_of_card_le
      · exact fun x hx => mem_erase.mpr
          ⟨fun h => huJ (h ▸ (mem_inter.mp hx).1),(mem_inter.mp hx).2⟩
      · rw [card_erase_of_mem hu,show U.card = 5 from hCount]
        exact hU4.ge
    have hSplit : (J ∩ H) \ (J ∩ U) = J ∩ X := by ext x; simp [X,U]; tauto
    rw [show (J ∩ H) \ (J ∩ (H.filter fun y => spokes G H y = 8)) = J ∩ X from hSplit] at hRaw
    have hJX3 : (J ∩ X).card = 3 := by
      have hSub : J ∩ U ⊆ J ∩ H := inter_subset_inter Subset.rfl (filter_subset _ _)
      have hh := card_sdiff_add_card_eq_card hSub
      rw [hSplit] at hh
      change (J ∩ U).card = 4 at hU4
      omega
    have hJQ : (J ∩ X) ∩ Q = {f u} := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpJX,hpQ⟩ := mem_inter.mp hp
        obtain ⟨x,hx,hxp⟩ := mem_image.mp hpQ
        have hxu : x = u := by
          by_contra hne
          have hxJU : x ∈ J ∩ U := hJU.symm ▸ mem_erase.mpr ⟨hne,hx⟩
          have hb : Bare G x p := hxp ▸ (hf x hx).2
          exact hJ (mem_inter.mp hxJU).1 (mem_inter.mp hpJX).1 hb.1.ne hb.1
        exact mem_singleton.mpr (hxp.symm.trans (congrArg f hxu))
      · rintro hp
        rw [mem_singleton.mp hp]
        exact mem_inter.mpr ⟨mem_inter.mpr ⟨hpJ,hpX⟩,mem_image.mpr ⟨u,hu,rfl⟩⟩
    have hJF2 : (J ∩ F).card = 2 := by
      have hh := card_sdiff_add_card_inter (J ∩ X) Q
      have he : (J ∩ X) \ Q = J ∩ F := by ext x; simp [F,and_assoc]
      rw [he,hJQ,card_singleton,hJX3] at hh
      omega
    change (∑ x ∈ J ∩ H, (7 - spokes G H x)) + bareRemainingExcess G H J u +
      (∑ y ∈ (H \ J).erase u, (2 - bareContacts G (J ∩ H) y - (if y ∈ U then 1 else 0))) ≤ 1
      at hBudget
    exact ⟨J,hJ,hJU,mem_inter.mpr ⟨hpJ,hpX⟩,hJX3,hJF2,by omega,by omega⟩

#print axioms noP_five_mixed_zero_exceptional_rows
end Erdos151.Order67.ThirteenHighThirteen
